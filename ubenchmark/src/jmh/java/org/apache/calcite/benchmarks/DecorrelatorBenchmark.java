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

import org.apache.calcite.plan.RelOptUtil;
import org.apache.calcite.plan.hep.HepPlanner;
import org.apache.calcite.plan.hep.HepProgram;
import org.apache.calcite.plan.hep.HepProgramBuilder;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.core.Correlate;
import org.apache.calcite.rel.core.RelFactories;
import org.apache.calcite.rel.rules.CoreRules;
import org.apache.calcite.sql2rel.RelDecorrelator;
import org.apache.calcite.sql2rel.TopDownGeneralDecorrelator;
import org.apache.calcite.test.Fixtures;
import org.apache.calcite.tools.RelBuilder;

import com.google.common.collect.ImmutableList;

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

import java.util.concurrent.TimeUnit;

/**
 * Benchmarks subquery removal ({@code SubQueryRemoveRule}) and decorrelation
 * using both {@link RelDecorrelator} and {@link TopDownGeneralDecorrelator}.
 *
 * <p>SQL queries are converted to {@link RelNode} with {@code expand=false}
 * once per trial so {@link #decorrelate()} measures subquery-to-correlate
 * expansion followed by decorrelation.
 */
@Fork(1)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
@State(Scope.Thread)
@Threads(1)
@SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
public class DecorrelatorBenchmark {

  @Param({"EXISTS", "SCALAR_AGG", "IN_SUBQUERY", "MULTI_CORRELATED"})
  String decorrQuery;

  @Param({"REL_DECORRELATOR", "TOP_DOWN"})
  String decorrelator;

  private RelNode initialRel;
  private HepProgram subQueryProgram;
  private boolean useTopDown;

  /**
   * Converts the correlated SQL query to a {@link RelNode} preserving
   * {@code RexSubQuery} nodes and builds the subquery-removal program once
   * per trial.
   */
  @Setup(Level.Trial)
  public void setup() {
    initialRel = Fixtures.forSqlToRel()
        .withDecorrelate(false)
        .withFactory(f ->
            f.withSqlToRelConfig(c ->
                c.withExpand(false)
                    .withDecorrelationEnabled(false)))
        .withSql(sqlFor(decorrQuery))
        .toRel();

    switch (decorrelator) {
    case "REL_DECORRELATOR":
      useTopDown = false;
      subQueryProgram = new HepProgramBuilder()
          .addRuleCollection(
              ImmutableList.of(
                  CoreRules.FILTER_SUB_QUERY_TO_CORRELATE,
                  CoreRules.PROJECT_SUB_QUERY_TO_CORRELATE,
                  CoreRules.JOIN_SUB_QUERY_TO_CORRELATE))
          .build();
      break;
    case "TOP_DOWN":
      useTopDown = true;
      subQueryProgram = new HepProgramBuilder()
          .addRuleCollection(
              ImmutableList.of(
                  CoreRules.FILTER_SUB_QUERY_TO_MARK_CORRELATE,
                  CoreRules.PROJECT_SUB_QUERY_TO_MARK_CORRELATE,
                  CoreRules.JOIN_SUB_QUERY_TO_CORRELATE))
          .build();
      break;
    default:
      throw new IllegalArgumentException("Unknown decorrelator: " + decorrelator);
    }

    // Verify once in setup that subquery removal and decorrelation eliminate
    // all RexSubQuery and Correlate nodes.
    final RelNode result = decorrelate();
    if (RelOptUtil.containsSubQuery(result) || containsCorrelate(result)) {
      throw new IllegalStateException(
          "Decorrelation left Correlate or RexSubQuery for " + decorrQuery
              + " (" + decorrelator + "):\n"
              + RelOptUtil.toString(result));
    }
  }

  private static boolean containsCorrelate(RelNode node) {
    if (node instanceof Correlate) {
      return true;
    }
    for (RelNode input : node.getInputs()) {
      if (containsCorrelate(input)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Runs subquery removal followed by decorrelation and returns the resulting
   * decorrelated {@link RelNode}.
   */
  @Benchmark
  public RelNode decorrelate() {
    initialRel.getCluster().invalidateMetadataQuery();
    final HepPlanner hepPlanner = new HepPlanner(subQueryProgram);
    hepPlanner.setRoot(initialRel);
    final RelNode removed = hepPlanner.findBestExp();
    final RelBuilder relBuilder =
        RelFactories.LOGICAL_BUILDER.create(removed.getCluster(), null);
    if (useTopDown) {
      return TopDownGeneralDecorrelator.decorrelateQuery(removed, relBuilder);
    }
    return RelDecorrelator.decorrelateQuery(removed, relBuilder);
  }

  private static String sqlFor(String name) {
    switch (name) {
    case "EXISTS":
      return "SELECT e.empno, e.ename\n"
          + "FROM emp e\n"
          + "WHERE EXISTS (\n"
          + "  SELECT 1 FROM dept d\n"
          + "  WHERE d.deptno = e.deptno AND d.name <> 'SALES'\n"
          + ")";
    case "SCALAR_AGG":
      return "SELECT e.empno, e.ename, e.sal\n"
          + "FROM emp e\n"
          + "WHERE e.sal > (\n"
          + "  SELECT AVG(e2.sal) FROM emp e2 WHERE e2.deptno = e.deptno\n"
          + ")";
    case "IN_SUBQUERY":
      return "SELECT e.empno, e.ename\n"
          + "FROM emp e\n"
          + "WHERE e.deptno IN (\n"
          + "  SELECT d.deptno FROM dept d WHERE d.name <> e.job\n"
          + ")";
    case "MULTI_CORRELATED":
      return "SELECT e.empno, e.ename\n"
          + "FROM emp e\n"
          + "WHERE EXISTS (\n"
          + "  SELECT 1 FROM dept d\n"
          + "  WHERE d.deptno = e.deptno AND d.name <> 'X'\n"
          + ")\n"
          + "AND e.sal > (\n"
          + "  SELECT AVG(e2.sal) FROM emp e2 WHERE e2.deptno = e.deptno\n"
          + ")";
    default:
      throw new IllegalArgumentException("Unknown decorrQuery: " + name);
    }
  }

  /**
   * Runs this benchmark standalone.
   */
  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(DecorrelatorBenchmark.class.getSimpleName())
        .detectJvmArgs()
        .build();
    new Runner(opt).run();
  }
}
