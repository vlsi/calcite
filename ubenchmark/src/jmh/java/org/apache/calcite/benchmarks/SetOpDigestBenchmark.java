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

import org.apache.calcite.plan.RelOptTable;
import org.apache.calcite.plan.hep.HepPlanner;
import org.apache.calcite.plan.hep.HepProgram;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.logical.LogicalIntersect;
import org.apache.calcite.rel.logical.LogicalMinus;
import org.apache.calcite.rel.logical.LogicalTableScan;
import org.apache.calcite.rel.logical.LogicalUnion;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.impl.AbstractTable;
import org.apache.calcite.sql.type.SqlTypeName;
import org.apache.calcite.tools.Frameworks;
import org.apache.calcite.tools.RelBuilder;

import com.google.common.collect.ImmutableList;

import org.jspecify.annotations.Nullable;
import org.openjdk.jmh.annotations.Benchmark;
import org.openjdk.jmh.annotations.BenchmarkMode;
import org.openjdk.jmh.annotations.Fork;
import org.openjdk.jmh.annotations.Level;
import org.openjdk.jmh.annotations.Measurement;
import org.openjdk.jmh.annotations.Mode;
import org.openjdk.jmh.annotations.OperationsPerInvocation;
import org.openjdk.jmh.annotations.OutputTimeUnit;
import org.openjdk.jmh.annotations.Param;
import org.openjdk.jmh.annotations.Scope;
import org.openjdk.jmh.annotations.Setup;
import org.openjdk.jmh.annotations.State;
import org.openjdk.jmh.annotations.Threads;
import org.openjdk.jmh.annotations.Warmup;
import org.openjdk.jmh.infra.Blackhole;

import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

import static java.util.Objects.requireNonNull;

/**
 * Benchmarks {@code HepPlanner}'s digest-based deduplication for
 * {@code UNION}/{@code INTERSECT}/{@code MINUS} trees. The rule program is
 * empty, so no rules run. The benchmark includes {@link HepPlanner}'s own
 * graph/digest-map bookkeeping on every node insert: a real
 * {@code deepHashCode} and, on a digest-map hit, a real {@code deepEquals}.
 *
 * <p>Small trees ({@code smallNodeCount = 2, 5, 10}) are executed in batches
 * of {@value #SMALL_BATCH_SIZE} fresh trees per invocation with
 * {@link OperationsPerInvocation} so {@code Level.Invocation} setup overhead
 * does not distort microsecond-scale measurements while still guaranteeing
 * uncached digests on every insert.
 *
 * <p>Note: both {@link #dedupOnInsert} and {@link #dedupOnInsertSmallBatch}
 * build fresh trees in {@code @Setup(Level.Invocation)}. When running with
 * JMH's {@code -prof gc}, allocations from {@code Level.Invocation} setup are
 * included in {@code gc.alloc.rate.norm}.
 */
@Fork(value = 1, jvmArgsPrepend = {"-Xss200m"})
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
@Threads(1)
public class SetOpDigestBenchmark {

  private static final HepProgram EMPTY_PROGRAM = HepProgram.builder().build();
  static final int SMALL_BATCH_SIZE = 200;

  /**
   * Shared base state for constructing fresh balanced {@code SetOp} trees.
   */
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public abstract static class TreeStateBase {
    RelBuilder builder;
    List<RelOptTable> templateTables;

    abstract String setOp();

    abstract int duplicatePercent();

    abstract int treeNodeCount();

    protected void initCluster() {
      int templateCount = templateCount();
      SchemaPlus rootSchema = Frameworks.createRootSchema(true);
      for (int i = 0; i < templateCount; i++) {
        rootSchema.add("EMP" + i, new AbstractTable() {
          @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
            return typeFactory.builder()
                .add("EMPNO", SqlTypeName.INTEGER)
                .build();
          }
        });
      }

      builder =
          RelBuilder.create(Frameworks.newConfigBuilder()
              .defaultSchema(rootSchema)
              .build());

      templateTables = new ArrayList<>(templateCount);
      for (int i = 0; i < templateCount; i++) {
        templateTables.add(
            requireNonNull(
                requireNonNull(builder.getRelOptSchema(), "relOptSchema")
                    .getTableForMember(ImmutableList.of("EMP" + i)),
                "table"));
      }
    }

    int templateCount() {
      int totalBranches = treeNodeCount() + 1;
      return Math.max(1, totalBranches * (100 - duplicatePercent()) / 100);
    }

    private RelNode makeBranch(int templateIndex) {
      return LogicalTableScan.create(
          builder.getCluster(), templateTables.get(templateIndex), ImmutableList.of());
    }

    private RelNode combine(RelNode left, RelNode right) {
      List<RelNode> inputs = ImmutableList.of(left, right);
      switch (setOp()) {
      case "INTERSECT":
        return LogicalIntersect.create(inputs, true);
      case "MINUS":
        return LogicalMinus.create(inputs, true);
      default:
        return LogicalUnion.create(inputs, true);
      }
    }

    /** Combines nodes pairwise into a balanced binary tree. */
    private RelNode balancedReduce(List<RelNode> nodes) {
      if (nodes.size() == 1) {
        return nodes.get(0);
      }
      List<RelNode> next = new ArrayList<>((nodes.size() + 1) / 2);
      int i = 0;
      for (; i + 1 < nodes.size(); i += 2) {
        next.add(combine(nodes.get(i), nodes.get(i + 1)));
      }
      if (i < nodes.size()) {
        // Odd one out: carried up a level unchanged.
        next.add(nodes.get(i));
      }
      return balancedReduce(next);
    }

    /** Builds a fresh tree; {@code duplicatePercent} controls the branch templates used. */
    RelNode newTree() {
      int totalBranches = treeNodeCount() + 1;
      int templateCount = templateCount();
      List<RelNode> branches = new ArrayList<>(totalBranches);
      for (int i = 0; i < totalBranches; i++) {
        branches.add(makeBranch(i % templateCount));
      }
      return balancedReduce(branches);
    }
  }

  /**
   * State for medium-to-large trees where a single {@code setRoot} call is
   * long enough that per-invocation setup overhead is negligible.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class LargeTreeState extends TreeStateBase {
    @Param({"UNION", "INTERSECT", "MINUS"})
    String setOp;

    /** Number of {@code SetOp} nodes in the tree. */
    @Param({"100", "1000", "10000"})
    int nodeCount;

    /**
     * 0 = every branch is unique, so every digest lookup misses. 100 = every
     * branch duplicates one of a handful of templates, so lookups hit and
     * {@code deepEquals} runs.
     */
    @Param({"0", "50", "100"})
    int duplicatePercent;

    RelNode root;

    @Override String setOp() {
      return setOp;
    }

    @Override int duplicatePercent() {
      return duplicatePercent;
    }

    @Override int treeNodeCount() {
      return nodeCount;
    }

    @Setup(Level.Trial)
    public void setupCluster() {
      initCluster();
    }

    /** Builds a fresh tree so {@link #dedupOnInsert} always sees uncached digests. */
    @Setup(Level.Invocation)
    public void prepareInvocation() {
      root = newTree();
    }
  }

  /**
   * State for small trees that prepares a batch of {@value #SMALL_BATCH_SIZE}
   * fresh trees per invocation so batched execution amortizes
   * {@code Level.Invocation} overhead.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class SmallTreeBatchState extends TreeStateBase {
    @Param({"UNION", "INTERSECT", "MINUS"})
    String setOp;

    /** Number of {@code SetOp} nodes in each small tree. */
    @Param({"2", "5", "10"})
    int smallNodeCount;

    /**
     * 0 = every branch is unique, so every digest lookup misses. 100 = every
     * branch duplicates one of a handful of templates, so lookups hit and
     * {@code deepEquals} runs.
     */
    @Param({"0", "50", "100"})
    int duplicatePercent;

    RelNode[] trees;

    @Override String setOp() {
      return setOp;
    }

    @Override int duplicatePercent() {
      return duplicatePercent;
    }

    @Override int treeNodeCount() {
      return smallNodeCount;
    }

    @Setup(Level.Trial)
    public void setupCluster() {
      initCluster();
    }

    @Setup(Level.Invocation)
    public void prepareInvocation() {
      RelNode[] batch = new RelNode[SMALL_BATCH_SIZE];
      for (int i = 0; i < SMALL_BATCH_SIZE; i++) {
        batch[i] = newTree();
      }
      trees = batch;
    }
  }

  @Benchmark
  public @Nullable RelNode dedupOnInsert(LargeTreeState state) {
    HepPlanner planner = new HepPlanner(EMPTY_PROGRAM);
    planner.setLargePlanMode(true);
    planner.setRoot(state.root);
    return planner.getRoot();
  }

  @Benchmark
  @OperationsPerInvocation(SMALL_BATCH_SIZE)
  public void dedupOnInsertSmallBatch(SmallTreeBatchState state, Blackhole bh) {
    for (RelNode tree : state.trees) {
      HepPlanner planner = new HepPlanner(EMPTY_PROGRAM);
      planner.setLargePlanMode(true);
      planner.setRoot(tree);
      bh.consume(planner.getRoot());
    }
  }
}
