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

import org.apache.calcite.adapter.java.AbstractQueryableTable;
import org.apache.calcite.config.Lex;
import org.apache.calcite.linq4j.Enumerable;
import org.apache.calcite.linq4j.Linq4j;
import org.apache.calcite.linq4j.QueryProvider;
import org.apache.calcite.linq4j.Queryable;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.impl.AbstractTable;
import org.apache.calcite.sql.SqlNode;
import org.apache.calcite.sql.parser.SqlParser;
import org.apache.calcite.sql.type.SqlTypeName;
import org.apache.calcite.tools.FrameworkConfig;
import org.apache.calcite.tools.Frameworks;
import org.apache.calcite.tools.Planner;
import org.apache.calcite.tools.Programs;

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
import org.openjdk.jmh.annotations.TearDown;
import org.openjdk.jmh.annotations.Threads;
import org.openjdk.jmh.annotations.Warmup;
import org.openjdk.jmh.profile.GCProfiler;
import org.openjdk.jmh.runner.Runner;
import org.openjdk.jmh.runner.RunnerException;
import org.openjdk.jmh.runner.options.Options;
import org.openjdk.jmh.runner.options.OptionsBuilder;

import java.util.List;
import java.util.Locale;
import java.util.Random;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks SQL parsing, validation, and SQL-to-{@link RelNode} conversion
 * as cleanly isolated stages.
 *
 * <p>Note: {@link #validate} and {@link #convertToRel} prepare a fresh
 * {@link Planner} in {@code @Setup(Level.Invocation)}. When running with JMH's
 * {@code -prof gc}, allocations from {@code Level.Invocation} setup are
 * included in {@code gc.alloc.rate.norm}.
 */
@Fork(value = 1, jvmArgsPrepend = "-Xmx2048m")
@Warmup(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MILLISECONDS)
@Threads(1)
public class RelNodeConversionBenchmark {

  /**
   * Common trial state holding the generated SQL string and
   * {@link FrameworkConfig}.
   */
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public abstract static class BaseState {
    String sql;
    SqlParser.Config parserConfig;
    FrameworkConfig config;

    protected void initTrial(int length, int columnLength) {
      StringBuilder sb = new StringBuilder();
      sb.append("select 1 ");
      Random rnd = new Random(424242L);
      for (int i = 0; i < length; i++) {
        sb.append(", ");
        sb.append(
            String.format(Locale.ROOT,
                "c%d / CASE WHEN c%d > %d THEN c%d ELSE c%d END ",
                rnd.nextInt(columnLength), i % columnLength,
                rnd.nextInt(columnLength), rnd.nextInt(columnLength),
                rnd.nextInt(columnLength)));
      }
      sb.append(" FROM test1");
      sql = sb.toString();

      final int cols = columnLength;
      AbstractTable t = new AbstractQueryableTable(Integer.class) {
        final List<Integer> items = ImmutableList.of();
        final Enumerable<Integer> enumerable = Linq4j.asEnumerable(items);

        @Override public <E> Queryable<E> asQueryable(
            QueryProvider queryProvider, SchemaPlus schema, String tableName) {
          return (Queryable<E>) enumerable.asQueryable();
        }

        @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
          RelDataTypeFactory.Builder builder = typeFactory.builder();
          for (int i = 0; i < cols; i++) {
            builder.add(String.format(Locale.ROOT, "c%d", i), SqlTypeName.INTEGER);
          }
          return builder.build();
        }
      };

      final SchemaPlus schema = Frameworks.createRootSchema(true);
      schema.add("test1", t);

      parserConfig = SqlParser.config().withLex(Lex.MYSQL);
      config = Frameworks.newConfigBuilder()
          .parserConfig(parserConfig)
          .defaultSchema(schema)
          .programs(Programs.ofRules(Programs.RULE_SET))
          .build();
    }
  }

  /** State for the isolated {@link #parse} stage. */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class ParseState extends BaseState {
    @Param({"100", "1000"})
    int length;

    @Param({"10", "100"})
    int columnLength;

    @Setup(Level.Trial)
    public void setUpTrial() {
      initTrial(length, columnLength);
    }
  }

  /**
   * State for the isolated {@link #validate} stage. Prepares a fresh
   * {@link Planner} in {@code PARSED} state before each invocation and closes
   * it afterwards so no planner or AST mutation leaks across invocations.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class ValidateState extends BaseState {
    @Param({"100", "1000"})
    int length;

    @Param({"10", "100"})
    int columnLength;

    Planner planner;
    SqlNode parsedNode;

    @Setup(Level.Trial)
    public void setUpTrial() {
      initTrial(length, columnLength);
    }

    @Setup(Level.Invocation)
    public void prepareInvocation() throws Exception {
      planner = Frameworks.getPlanner(config);
      parsedNode = planner.parse(sql);
    }

    @TearDown(Level.Invocation)
    public void tearDownInvocation() {
      planner.close();
    }
  }

  /**
   * State for the isolated {@link #convertToRel} stage. Prepares a fresh
   * {@link Planner} in {@code VALIDATED} state before each invocation and
   * closes it afterwards so {@code Planner.rel} always starts cleanly.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class ConvertToRelState extends BaseState {
    @Param({"100", "1000"})
    int length;

    @Param({"10", "100"})
    int columnLength;

    Planner planner;
    SqlNode validatedNode;

    @Setup(Level.Trial)
    public void setUpTrial() {
      initTrial(length, columnLength);
    }

    @Setup(Level.Invocation)
    public void prepareInvocation() throws Exception {
      planner = Frameworks.getPlanner(config);
      validatedNode = planner.validate(planner.parse(sql));
    }

    @TearDown(Level.Invocation)
    public void tearDownInvocation() {
      planner.close();
    }
  }

  /**
   * Benchmarks pure SQL parsing via {@link SqlParser}, isolated from
   * {@link Planner} and rule-set initialization.
   */
  @Benchmark
  public SqlNode parse(ParseState state) throws Exception {
    return SqlParser.create(state.sql, state.parserConfig).parseQuery();
  }

  @Benchmark
  public SqlNode validate(ValidateState state) throws Exception {
    return state.planner.validate(state.parsedNode);
  }

  @Benchmark
  public RelNode convertToRel(ConvertToRelState state) throws Exception {
    return state.planner.rel(state.validatedNode).project();
  }

  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(RelNodeConversionBenchmark.class.getSimpleName())
        .addProfiler(GCProfiler.class)
        .detectJvmArgs()
        .build();

    new Runner(opt).run();
  }
}
