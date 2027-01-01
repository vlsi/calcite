/*
 * Licensed to the Apache Software Foundation (ASF) under one or more
 * contributor license agreements.  See the NOTICE file distributed with
 * this work for additional information regarding copyright ownership.
 * The ASF licenses this file to you under the Apache License, Version 2.0
 * (the "License"); you may not use this file except in compliance with
 * the License.  You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
package org.apache.calcite.benchmarks;

import org.apache.calcite.DataContexts;
import org.apache.calcite.jdbc.JavaTypeFactoryImpl;
import org.apache.calcite.plan.RelOptPredicateList;
import org.apache.calcite.plan.RexImplicationChecker;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rel.type.RelDataTypeSystem;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.rex.RexExecutor;
import org.apache.calcite.rex.RexExecutorImpl;
import org.apache.calcite.rex.RexNode;
import org.apache.calcite.rex.RexSimplify;
import org.apache.calcite.rex.RexUnknownAs;
import org.apache.calcite.sql.fun.SqlStdOperatorTable;
import org.apache.calcite.sql.type.SqlTypeName;

import org.openjdk.jmh.annotations.Benchmark;
import org.openjdk.jmh.annotations.BenchmarkMode;
import org.openjdk.jmh.annotations.Fork;
import org.openjdk.jmh.annotations.Level;
import org.openjdk.jmh.annotations.Measurement;
import org.openjdk.jmh.annotations.Mode;
import org.openjdk.jmh.annotations.OutputTimeUnit;
import org.openjdk.jmh.annotations.Param;
import org.openjdk.jmh.annotations.Scope;
import org.openjdk.jmh.annotations.Setup;
import org.openjdk.jmh.annotations.State;
import org.openjdk.jmh.annotations.Threads;
import org.openjdk.jmh.annotations.Warmup;
import org.openjdk.jmh.runner.Runner;
import org.openjdk.jmh.runner.RunnerException;
import org.openjdk.jmh.runner.options.Options;
import org.openjdk.jmh.runner.options.OptionsBuilder;

import java.math.BigDecimal;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks {@link RexSimplify} and {@link RexImplicationChecker} over
 * representative expression workloads.
 *
 * <p>Covers deep boolean conjunctions/disjunctions, {@code SEARCH}/{@code Sarg}
 * range merging (CALCITE-7194), boolean {@code CASE} expressions over nullable
 * operands (CALCITE-8066), and multi-conjunct predicate implication checks
 * via {@link RexImplicationChecker#implies} (including {@link RexExecutorImpl}
 * Janino compilation on interval bounds).
 */
@Fork(1)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
@State(Scope.Thread)
@Threads(1)
@SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
public class RexSimplifyBenchmark {

  @Param({"DEEP_AND_OR", "SEARCH_RANGES", "BOOLEAN_CASE_NULLABLE", "IMPLICATION_CHECK"})
  String workload;

  @Param({"10", "50"})
  int exprSize;

  private RexSimplify simplify;
  private RexImplicationChecker implicationChecker;
  private RexNode expression;
  private RexNode implicationFirst;
  private RexNode implicationSecond;
  private RexNode implicationNonImplied;

  /**
   * Constructs the {@link RexBuilder}, {@link RexSimplify},
   * {@link RexImplicationChecker}, and workload expressions once per trial.
   */
  @Setup(Level.Trial)
  public void setup() {
    final RelDataTypeFactory typeFactory = new JavaTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
    final RexBuilder rexBuilder = new RexBuilder(typeFactory);
    final RexExecutor executor = new RexExecutorImpl(DataContexts.EMPTY);

    final RelDataType intNotNull = typeFactory.createSqlType(SqlTypeName.INTEGER);
    final RelDataType intNullable = typeFactory.createTypeWithNullability(intNotNull, true);
    final RelDataType varcharNotNull = typeFactory.createSqlType(SqlTypeName.VARCHAR, 32);
    final RelDataType varcharNullable =
        typeFactory.createTypeWithNullability(varcharNotNull, true);

    final RelDataType rowType;
    if ("IMPLICATION_CHECK".equals(workload)) {
      final RelDataTypeFactory.Builder rowBuilder = typeFactory.builder();
      for (int i = 0; i < exprSize; i++) {
        rowBuilder.add("c" + i, intNullable);
      }
      rowType = rowBuilder.build();
    } else {
      rowType = typeFactory.builder()
          .add("c0", intNullable)
          .add("c1", intNullable)
          .add("c2", intNotNull)
          .add("c3", intNullable)
          .add("c4", varcharNullable)
          .add("c5", varcharNotNull)
          .build();
    }

    simplify = new RexSimplify(rexBuilder, RelOptPredicateList.EMPTY, executor);
    implicationChecker = new RexImplicationChecker(rexBuilder, executor, rowType);

    final RexNode c0 = rexBuilder.makeInputRef(intNullable, 0);
    final RexNode c1 = rexBuilder.makeInputRef(intNullable, 1);
    final RexNode c2 = rexBuilder.makeInputRef(intNotNull, 2);
    final RexNode c3 = rexBuilder.makeInputRef(intNullable, 3);
    final RexNode c4 = rexBuilder.makeInputRef(varcharNullable, 4);

    switch (workload) {
    case "DEEP_AND_OR":
      expression = buildDeepAndOr(rexBuilder, c0, c1, c2, c3, exprSize);
      break;
    case "SEARCH_RANGES":
      expression = buildSearchRanges(rexBuilder, c0, c1, exprSize);
      break;
    case "BOOLEAN_CASE_NULLABLE":
      expression = buildBooleanCaseNullable(rexBuilder, c4, exprSize);
      break;
    case "IMPLICATION_CHECK":
      buildImplicationPredicates(rexBuilder, intNullable, exprSize);
      if (!implicationChecker.implies(implicationFirst, implicationSecond)) {
        throw new IllegalStateException("Expected first predicate to imply second");
      }
      if (implicationChecker.implies(implicationFirst, implicationNonImplied)) {
        throw new IllegalStateException("Expected first predicate not to imply non-implied");
      }
      break;
    default:
      throw new IllegalArgumentException("Unknown workload: " + workload);
    }
  }

  /**
   * Executes the configured simplification or implication check workload.
   */
  @Benchmark
  public Object simplifyOrImply() {
    switch (workload) {
    case "DEEP_AND_OR":
    case "SEARCH_RANGES":
      return simplify.simplifyUnknownAs(expression, RexUnknownAs.UNKNOWN);
    case "BOOLEAN_CASE_NULLABLE":
      return simplify.simplifyUnknownAsFalse(expression);
    case "IMPLICATION_CHECK":
      boolean implied = implicationChecker.implies(implicationFirst, implicationSecond);
      boolean notImplied = implicationChecker.implies(implicationFirst, implicationNonImplied);
      return implied && !notImplied;
    default:
      throw new IllegalArgumentException("Unknown workload: " + workload);
    }
  }

  private static RexNode buildDeepAndOr(RexBuilder b, RexNode c0, RexNode c1,
      RexNode c2, RexNode c3, int size) {
    final List<RexNode> conjuncts = new ArrayList<>(size + 4);
    conjuncts.add(b.makeCall(SqlStdOperatorTable.IS_NOT_NULL, c0));
    conjuncts.add(ge(b, c2, 0));
    for (int i = 0; i < size; i++) {
      final int base = i * 5;
      final RexNode branchA =
          and(b,
              ge(b, c0, base - 5),
              ge(b, c0, base),
              le(b, c0, base + 20),
              le(b, c0, base + 30),
              gt(b, c1, base - 2));
      final RexNode branchB =
          and(b,
              ge(b, c0, base + 5),
              le(b, c0, base + 15),
              gt(b, c1, base),
              eq(b, c3, i % 7));
      final RexNode clause =
          or(b,
              branchA,
              branchB,
              and(b, eq(b, c2, base), gt(b, c1, base - 2)));
      conjuncts.add(clause);
    }
    return b.makeCall(SqlStdOperatorTable.AND, conjuncts);
  }

  private static RexNode buildSearchRanges(RexBuilder b, RexNode c0, RexNode c1, int size) {
    final List<RexNode> disjuncts = new ArrayList<>(size * 2);
    final RexNode sum = b.makeCall(SqlStdOperatorTable.PLUS, c0, c1);
    for (int i = 0; i < size; i++) {
      disjuncts.add(eq(b, c0, i * 3));
      if (i % 2 == 0) {
        disjuncts.add(
            and(b,
                ge(b, c0, i * 4),
                le(b, c0, i * 4 + 6)));
      } else {
        disjuncts.add(eq(b, sum, i * 10));
      }
    }
    return b.makeCall(SqlStdOperatorTable.OR, disjuncts);
  }

  private static RexNode buildBooleanCaseNullable(RexBuilder b, RexNode varcharCol, int size) {
    final List<RexNode> operands = new ArrayList<>(size * 2 + 1);
    final RexNode trueLit = b.makeLiteral(true);
    final RexNode falseLit = b.makeLiteral(false);
    for (int i = 0; i < size; i++) {
      operands.add(b.makeCall(SqlStdOperatorTable.EQUALS, varcharCol, b.makeLiteral("K" + i)));
      operands.add(i % 8 == 0 ? trueLit : falseLit);
    }
    operands.add(falseLit);
    return b.makeCall(SqlStdOperatorTable.CASE, operands);
  }

  private void buildImplicationPredicates(RexBuilder b, RelDataType intNullable, int size) {
    final List<RexNode> firstConjuncts = new ArrayList<>(size + 2);
    final List<RexNode> secondConjuncts = new ArrayList<>(size + 2);
    final List<RexNode> nonImpliedConjuncts = new ArrayList<>(size + 2);

    // RexImplicationChecker supports at most 2 comparisons per column and takes
    // the Cartesian product across columns, so give the first 2 columns bounded
    // intervals (2x2 = 4 points) and remaining columns single range/equality bounds.
    // For the negative case, keep the same operator direction on the last column
    // and tighten its bound so every exprSize takes the full supported evaluation path.
    for (int i = 0; i < size; i++) {
      final RexNode col = b.makeInputRef(intNullable, i);
      final int lo = 100 + i * 2;
      final int hi = 1000 - i * 2;
      final boolean isLast = i == size - 1;
      if (i < 2) {
        firstConjuncts.add(ge(b, col, lo));
        firstConjuncts.add(le(b, col, hi));
        secondConjuncts.add(ge(b, col, lo - 50));
        secondConjuncts.add(le(b, col, hi + 50));
        nonImpliedConjuncts.add(ge(b, col, lo - 50));
        nonImpliedConjuncts.add(le(b, col, hi + 50));
      } else if (i % 3 == 0) {
        firstConjuncts.add(eq(b, col, lo));
        secondConjuncts.add(ge(b, col, lo - 10));
        nonImpliedConjuncts.add(ge(b, col, isLast ? lo + 500 : lo - 10));
      } else if (i % 3 == 1) {
        firstConjuncts.add(le(b, col, hi));
        secondConjuncts.add(le(b, col, hi + 50));
        nonImpliedConjuncts.add(le(b, col, isLast ? hi - 500 : hi + 50));
      } else {
        firstConjuncts.add(gt(b, col, lo));
        secondConjuncts.add(gt(b, col, lo - 25));
        nonImpliedConjuncts.add(gt(b, col, isLast ? lo + 500 : lo - 25));
      }
    }

    implicationFirst = b.makeCall(SqlStdOperatorTable.AND, firstConjuncts);
    implicationSecond = b.makeCall(SqlStdOperatorTable.AND, secondConjuncts);
    implicationNonImplied = b.makeCall(SqlStdOperatorTable.AND, nonImpliedConjuncts);
  }

  private static RexNode eq(RexBuilder b, RexNode left, int val) {
    return b.makeCall(SqlStdOperatorTable.EQUALS, left,
        b.makeExactLiteral(BigDecimal.valueOf(val)));
  }

  private static RexNode gt(RexBuilder b, RexNode left, int val) {
    return b.makeCall(SqlStdOperatorTable.GREATER_THAN, left,
        b.makeExactLiteral(BigDecimal.valueOf(val)));
  }

  private static RexNode ge(RexBuilder b, RexNode left, int val) {
    return b.makeCall(SqlStdOperatorTable.GREATER_THAN_OR_EQUAL, left,
        b.makeExactLiteral(BigDecimal.valueOf(val)));
  }

  private static RexNode le(RexBuilder b, RexNode left, int val) {
    return b.makeCall(SqlStdOperatorTable.LESS_THAN_OR_EQUAL, left,
        b.makeExactLiteral(BigDecimal.valueOf(val)));
  }

  private static RexNode and(RexBuilder b, RexNode... ops) {
    return b.makeCall(SqlStdOperatorTable.AND, ops);
  }

  private static RexNode or(RexBuilder b, RexNode... ops) {
    return b.makeCall(SqlStdOperatorTable.OR, ops);
  }

  /**
   * Runs this benchmark standalone.
   */
  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(RexSimplifyBenchmark.class.getSimpleName())
        .detectJvmArgs()
        .build();
    new Runner(opt).run();
  }
}
