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

import org.apache.calcite.util.graph.DefaultDirectedGraph;
import org.apache.calcite.util.graph.DefaultEdge;
import org.apache.calcite.util.graph.DirectedGraph;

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
import org.openjdk.jmh.runner.Runner;
import org.openjdk.jmh.runner.RunnerException;
import org.openjdk.jmh.runner.options.Options;
import org.openjdk.jmh.runner.options.OptionsBuilder;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks for {@link org.apache.calcite.util.graph.DefaultDirectedGraph}.
 *
 * <p>Read-only benchmarks share a graph built once per trial, while mutating
 * benchmarks operate on a 12-layer binary tree (4,095 vertices, 4,094 edges)
 * in batch per invocation so setup cost does not distort sub-microsecond
 * operations. {@link #addVertexBenchmark}, {@link #addEdgeBenchmark}, and
 * {@link #removeEdgeBenchmark} use {@link OperationsPerInvocation} so reported
 * scores are normalized per vertex/edge.
 *
 * <p>Note: {@link #addEdgeBenchmark}, {@link #removeEdgeBenchmark}, and
 * {@link #removeAllVertices} rebuild the graph in
 * {@code @Setup(Level.Invocation)}. When running with JMH's {@code -prof gc},
 * allocations from {@code Level.Invocation} setup are included in
 * {@code gc.alloc.rate.norm}.
 */
@Fork(1)
@Warmup(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Threads(1)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
public class DefaultDirectedGraphBenchmark {

  static final int NUM_LAYERS = 12;
  static final int NUM_NODES = (1 << NUM_LAYERS) - 1;
  static final int NUM_EDGES = NUM_NODES - 1;

  /** Node in the graph. */
  private static final class Node {
    final int id;

    private Node(int id) {
      this.id = id;
    }

    @Override public boolean equals(@Nullable Object o) {
      return o == this
          || o instanceof Node
          && ((Node) o).id == id;
    }

    @Override public int hashCode() {
      return Objects.hash(id);
    }
  }

  /** Precomputed binary tree topology (vertices and parent-child edge arrays). */
  private static final class TreeTopology {
    final List<Node> nodes;
    final Node[] edgeSources;
    final Node[] edgeTargets;

    TreeTopology(int layers) {
      int totalNodes = (1 << layers) - 1;
      nodes = new ArrayList<>(totalNodes);
      edgeSources = new Node[totalNodes - 1];
      edgeTargets = new Node[totalNodes - 1];

      for (int id = 1; id <= totalNodes; id++) {
        nodes.add(new Node(id));
      }
      int edgeIdx = 0;
      for (int i = 0; i < (totalNodes - 1) / 2; i++) {
        Node parent = nodes.get(i);
        edgeSources[edgeIdx] = parent;
        edgeTargets[edgeIdx] = nodes.get(2 * i + 1);
        edgeIdx++;
        edgeSources[edgeIdx] = parent;
        edgeTargets[edgeIdx] = nodes.get(2 * i + 2);
        edgeIdx++;
      }
    }

    DirectedGraph<Node, DefaultEdge> buildVerticesOnlyGraph() {
      DirectedGraph<Node, DefaultEdge> graph = DefaultDirectedGraph.create();
      for (Node node : nodes) {
        graph.addVertex(node);
      }
      return graph;
    }

    DirectedGraph<Node, DefaultEdge> buildFullGraph() {
      DirectedGraph<Node, DefaultEdge> graph = buildVerticesOnlyGraph();
      for (int i = 0; i < edgeSources.length; i++) {
        graph.addEdge(edgeSources[i], edgeTargets[i]);
      }
      return graph;
    }
  }

  /**
   * Read-only graph state initialized once per trial for lookup benchmarks.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup
  public static class ReadOnlyGraphState {
    TreeTopology topology;
    DirectedGraph<Node, DefaultEdge> graph;

    @Setup(Level.Trial)
    public void setUp() {
      topology = new TreeTopology(NUM_LAYERS);
      graph = topology.buildFullGraph();
    }
  }

  /**
   * State with all vertices present and no edges, reset per invocation for
   * batched {@code addEdge} benchmarking.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup
  public static class EmptyEdgesGraphState {
    TreeTopology topology;
    DirectedGraph<Node, DefaultEdge> graph;

    @Setup(Level.Trial)
    public void setUpTrial() {
      topology = new TreeTopology(NUM_LAYERS);
    }

    @Setup(Level.Invocation)
    public void setUpInvocation() {
      graph = topology.buildVerticesOnlyGraph();
    }
  }

  /**
   * Mutable full-graph state reset per invocation for batched
   * {@code removeEdge} benchmarking.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup
  public static class MutableGraphState {
    TreeTopology topology;
    DirectedGraph<Node, DefaultEdge> graph;

    @Setup(Level.Trial)
    public void setUpTrial() {
      topology = new TreeTopology(NUM_LAYERS);
    }

    @Setup(Level.Invocation)
    public void setUpInvocation() {
      graph = topology.buildFullGraph();
    }
  }

  /**
   * Mutable graph state parameterized by {@link #removePercent} for
   * {@code removeAllVertices} benchmarking.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class RemoveVerticesGraphState {
    @Param({"10", "50", "100"})
    int removePercent;

    TreeTopology topology;
    List<Node> nodesToRemove;
    DirectedGraph<Node, DefaultEdge> graph;

    @Setup(Level.Trial)
    public void setUpTrial() {
      topology = new TreeTopology(NUM_LAYERS);
      int count = topology.nodes.size() * removePercent / 100;
      nodesToRemove = new ArrayList<>(topology.nodes.subList(0, count));
    }

    @Setup(Level.Invocation)
    public void setUpInvocation() {
      graph = topology.buildFullGraph();
    }
  }

  @Benchmark
  public int getInwardEdgesBenchmark(ReadOnlyGraphState state) {
    int sum = 0;
    int curId = 1;
    for (int i = 0; i < NUM_LAYERS; i++) {
      Node curNode = state.topology.nodes.get(curId - 1);
      sum += state.graph.getInwardEdges(curNode).size();
      curId *= 2;
    }
    return sum;
  }

  @Benchmark
  public int getOutwardEdgesBenchmark(ReadOnlyGraphState state) {
    int sum = 0;
    int curId = 1;
    for (int i = 0; i < NUM_LAYERS; i++) {
      Node curNode = state.topology.nodes.get(curId - 1);
      sum += state.graph.getOutwardEdges(curNode).size();
      curId *= 2;
    }
    return sum;
  }

  @Benchmark
  public @Nullable DefaultEdge getEdgeBenchmark(ReadOnlyGraphState state) {
    return state.graph.getEdge(state.topology.nodes.get(0),
        state.topology.nodes.get(1));
  }

  @Benchmark
  @OperationsPerInvocation(NUM_NODES)
  public int addVertexBenchmark(ReadOnlyGraphState state) {
    DirectedGraph<Node, DefaultEdge> graph = DefaultDirectedGraph.create();
    int added = 0;
    for (Node node : state.topology.nodes) {
      if (graph.addVertex(node)) {
        added++;
      }
    }
    return added;
  }

  @Benchmark
  @OperationsPerInvocation(NUM_EDGES)
  public int addEdgeBenchmark(EmptyEdgesGraphState state) {
    Node[] sources = state.topology.edgeSources;
    Node[] targets = state.topology.edgeTargets;
    DirectedGraph<Node, DefaultEdge> graph = state.graph;
    int added = 0;
    for (int i = 0; i < sources.length; i++) {
      if (graph.addEdge(sources[i], targets[i]) != null) {
        added++;
      }
    }
    return added;
  }

  @Benchmark
  @OperationsPerInvocation(NUM_EDGES)
  public int removeEdgeBenchmark(MutableGraphState state) {
    Node[] sources = state.topology.edgeSources;
    Node[] targets = state.topology.edgeTargets;
    DirectedGraph<Node, DefaultEdge> graph = state.graph;
    int removed = 0;
    for (int i = 0; i < sources.length; i++) {
      if (graph.removeEdge(sources[i], targets[i])) {
        removed++;
      }
    }
    return removed;
  }

  @Benchmark
  public int removeAllVertices(RemoveVerticesGraphState state) {
    state.graph.removeAllVertices(state.nodesToRemove);
    return state.graph.vertexSet().size();
  }

  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(DefaultDirectedGraphBenchmark.class.getName())
        .forks(1)
        .build();

    new Runner(opt).run();
  }
}
