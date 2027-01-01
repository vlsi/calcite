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
package org.apache.calcite.adapter.enumerable;

import org.apache.calcite.jdbc.JavaTypeFactoryImpl;
import org.apache.calcite.linq4j.tree.ClassDeclaration;
import org.apache.calcite.linq4j.tree.Expressions;
import org.apache.calcite.plan.ConventionTraitDef;
import org.apache.calcite.plan.RelOptCluster;
import org.apache.calcite.plan.RelTraitSet;
import org.apache.calcite.plan.volcano.VolcanoPlanner;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.core.JoinRelType;
import org.apache.calcite.rel.core.RelFactories;
import org.apache.calcite.rel.rules.CoreRules;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rel.type.RelDataTypeSystem;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.rex.RexNode;
import org.apache.calcite.runtime.Bindable;
import org.apache.calcite.tools.RelBuilder;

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
import org.openjdk.jmh.profile.GCProfiler;
import org.openjdk.jmh.runner.Runner;
import org.openjdk.jmh.runner.RunnerException;
import org.openjdk.jmh.runner.options.Options;
import org.openjdk.jmh.runner.options.OptionsBuilder;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks Calcite's enumerable code generation and Janino compilation
 * pipeline.
 *
 * <p>Measures {@link EnumerableRelImplementor#implementRoot} (RelNode to
 * linq4j {@link ClassDeclaration} and Java source) separately from
 * {@link EnumerableInterpretable#getBindable} (cache hit vs cache miss) and
 * end-to-end {@link EnumerableInterpretable#toBindable}.
 */
@Fork(value = 1, jvmArgsPrepend = "-Xmx1024m")
@Warmup(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Threads(1)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
@BenchmarkMode(Mode.AverageTime)
public class CodeGenerationBenchmark {

  /**
   * State holding pre-planned {@link EnumerableRel} trees and their generated
   * linq4j {@link ClassDeclaration} / Java source strings.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class QueryState {
    /**
     * The number of distinct queries to be generated.
     */
    @Param({"1", "10"})
    int queries;

    /**
     * The number of joins for each generated query.
     */
    @Param({"1", "5", "10"})
    int joins;

    /**
     * The number of disjunctions for each generated query.
     */
    @Param({"1", "10"})
    int whereClauseDisjunctions;

    PlanInfo[] planInfos;

    private int currentPlan;
    private long missCounter;

    @Setup(Level.Trial)
    public void setup() {
      planInfos = new PlanInfo[queries];
      currentPlan = 0;
      missCounter = 0L;

      VolcanoPlanner planner = new VolcanoPlanner();
      planner.addRelTraitDef(ConventionTraitDef.INSTANCE);
      planner.addRule(CoreRules.FILTER_TO_CALC);
      planner.addRule(CoreRules.PROJECT_TO_CALC);
      planner.addRule(EnumerableRules.ENUMERABLE_CALC_RULE);
      planner.addRule(EnumerableRules.ENUMERABLE_JOIN_RULE);
      planner.addRule(EnumerableRules.ENUMERABLE_VALUES_RULE);

      RelDataTypeFactory typeFactory =
          new JavaTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
      RelOptCluster cluster = RelOptCluster.create(planner, new RexBuilder(typeFactory));
      RelTraitSet desiredTraits =
          cluster.traitSet().replace(EnumerableConvention.INSTANCE);

      RelBuilder relBuilder = RelFactories.LOGICAL_BUILDER.create(cluster, null);
      // Generates queries of the following form depending on the configuration parameters.
      // SELECT `t`.`name`
      // FROM (VALUES (1, 'Value0')) AS `t` (`id`, `name`)
      // INNER JOIN (VALUES (1, 'Value1')) AS `t0` (`id`, `name`) ON `t`.`id` = `t0`.`id`
      // ...
      // WHERE `t`.`name` = 'name0' OR ... OR `t`.`id` = i
      for (int i = 0; i < queries; i++) {
        relBuilder.values(new String[]{"id", "name"}, 1, "Value0");
        for (int j = 1; j <= joins; j++) {
          relBuilder
              .values(new String[]{"id", "name"}, j, "Value" + j)
              .join(JoinRelType.INNER, "id");
        }

        List<RexNode> disjunctions = new ArrayList<>();
        for (int j = 0; j < whereClauseDisjunctions; j++) {
          disjunctions.add(
              relBuilder.equals(
                  relBuilder.field("name"),
                  relBuilder.literal("name" + j)));
        }
        disjunctions.add(
            relBuilder.equals(
                relBuilder.field("id"),
                relBuilder.literal(i)));
        RelNode query =
            relBuilder
                .filter(relBuilder.or(disjunctions))
                .project(relBuilder.field("name"))
                .build();

        RelNode query0 = planner.changeTraits(query, desiredTraits);
        planner.setRoot(query0);

        EnumerableRel plan = (EnumerableRel) planner.findBestExp();
        EnumerableRelImplementor relImplementor =
            new EnumerableRelImplementor(plan.getCluster().getRexBuilder(),
                Collections.emptyMap());
        ClassDeclaration classExpr =
            relImplementor.implementRoot(plan, EnumerableRel.Prefer.ARRAY);
        String javaCode =
            Expressions.toString(classExpr.memberDeclarations, "\n", false);
        planInfos[i] =
            new PlanInfo(plan, classExpr, javaCode, plan.getRowType().getFieldCount());
      }
    }

    PlanInfo nextPlan() {
      PlanInfo info = planInfos[currentPlan];
      currentPlan = (currentPlan + 1) % queries;
      return info;
    }

    long nextMissId() {
      return missCounter++;
    }
  }

  /** Precomputed plan and generated Java source for a single query. */
  private static final class PlanInfo {
    final EnumerableRel plan;
    final ClassDeclaration classExpr;
    final String javaCode;
    final int fieldCount;

    PlanInfo(EnumerableRel plan, ClassDeclaration classExpr, String javaCode,
        int fieldCount) {
      this.plan = plan;
      this.classExpr = classExpr;
      this.javaCode = javaCode;
      this.fieldCount = fieldCount;
    }
  }

  /**
   * Benchmarks {@link EnumerableRelImplementor#implementRoot} and Java source
   * rendering from an {@link EnumerableRel} plan without invoking Janino.
   */
  @Benchmark
  public String implementRoot(QueryState state) {
    PlanInfo info = state.nextPlan();
    EnumerableRelImplementor relImplementor =
        new EnumerableRelImplementor(info.plan.getCluster().getRexBuilder(),
            Collections.emptyMap());
    ClassDeclaration expr =
        relImplementor.implementRoot(info.plan, EnumerableRel.Prefer.ARRAY);
    return Expressions.toString(expr.memberDeclarations, "\n", false);
  }

  /**
   * Benchmarks {@link EnumerableInterpretable#getBindable} with Calcite's
   * {@code BINDABLE_CACHE} enabled and warmed up (cache hit path).
   *
   * <p>Measures the full production {@code getBindable} cache-hit path,
   * including Janino compiler instantiation, class source concatenation,
   * {@link EnumerableInterpretable.StaticFieldDetector} AST scan, and
   * {@code BINDABLE_CACHE} lookup.
   */
  @Benchmark
  @Fork(value = 1, jvmArgsPrepend = {
      "-Xmx1024m",
      "-Dcalcite.bindable.cache.maxSize=1000"
  })
  public Bindable<?> getBindableCacheHit(QueryState state) throws Exception {
    PlanInfo info = state.nextPlan();
    return EnumerableInterpretable.getBindable(info.classExpr, info.javaCode,
        info.fieldCount);
  }

  /**
   * Benchmarks {@link EnumerableInterpretable#getBindable} with Calcite's
   * {@code BINDABLE_CACHE} enabled on guaranteed cache misses (full Janino
   * compilation + classloading + cache insertion).
   */
  @Benchmark
  @Fork(value = 1, jvmArgsPrepend = {
      "-Xmx1024m",
      "-Dcalcite.bindable.cache.maxSize=1000"
  })
  public Bindable<?> getBindableCacheMiss(QueryState state) throws Exception {
    PlanInfo info = state.nextPlan();
    String uniqueBody = info.javaCode + "\n// miss-" + state.nextMissId();
    return EnumerableInterpretable.getBindable(info.classExpr, uniqueBody,
        info.fieldCount);
  }

  /**
   * Benchmarks Calcite's full end-to-end
   * {@link EnumerableInterpretable#toBindable} pipeline (implementRoot +
   * source rendering + Janino compilation) with default uncached settings.
   */
  @Benchmark
  @Fork(value = 1, jvmArgsPrepend = {
      "-Xmx1024m",
      "-Dcalcite.bindable.cache.maxSize=0"
  })
  public Bindable<?> toBindable(QueryState state) {
    PlanInfo info = state.nextPlan();
    return EnumerableInterpretable.toBindable(Collections.emptyMap(), null,
        info.plan, EnumerableRel.Prefer.ARRAY);
  }

  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(CodeGenerationBenchmark.class.getName())
        .addProfiler(GCProfiler.class)
        .detectJvmArgs()
        .build();

    new Runner(opt).run();
  }
}
