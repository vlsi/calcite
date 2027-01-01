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

import org.apache.calcite.plan.RelOptCluster;
import org.apache.calcite.plan.RelOptPredicateList;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.core.JoinRelType;
import org.apache.calcite.rel.metadata.DefaultRelMetadataProvider;
import org.apache.calcite.rel.metadata.JaninoRelMetadataProvider;
import org.apache.calcite.rel.metadata.MetadataHandlerProvider;
import org.apache.calcite.rel.metadata.ProxyingMetadataHandlerProvider;
import org.apache.calcite.rel.metadata.RelColumnOrigin;
import org.apache.calcite.rel.metadata.RelMetadataQuery;
import org.apache.calcite.rel.metadata.RelMetadataQueryBase;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rex.RexNode;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.Statistic;
import org.apache.calcite.schema.Statistics;
import org.apache.calcite.schema.impl.AbstractTable;
import org.apache.calcite.sql.type.SqlTypeName;
import org.apache.calcite.tools.Frameworks;
import org.apache.calcite.tools.RelBuilder;
import org.apache.calcite.util.ImmutableBitSet;

import com.google.common.collect.ImmutableList;

import org.jspecify.annotations.Nullable;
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

import java.util.Set;
import java.util.concurrent.TimeUnit;
import java.util.function.Supplier;

/**
 * Benchmarks {@link RelMetadataQuery} retrieval performance on a multi-join,
 * filtered, aggregated star-schema plan.
 *
 * <p>The plan is built once per trial so only metadata computation and dispatch
 * are measured. Four explicit modes are compared:
 * <ul>
 *   <li>{@code JANINO_WARM}: reuses a pre-populated {@link RelMetadataQuery}
 *       backed by {@link JaninoRelMetadataProvider}, measuring warm cache hits
 *       in {@code mq.map}.</li>
 *   <li>{@code JANINO_FRESH}: invalidates the cluster's
 *       {@link RelMetadataQuery} on every call and recomputes metadata from
 *       scratch via {@link JaninoRelMetadataProvider}.</li>
 *   <li>{@code PROXYING_REUSED_MQ}: reuses a single {@link RelMetadataQuery}
 *       backed by {@link ProxyingMetadataHandlerProvider}. Note that
 *       {@code ReflectiveRelMetadataProvider} uses {@code mq.map} only for
 *       cycle detection and removes entries in {@code finally}, so proxying
 *       never caches results; reusing the {@link RelMetadataQuery} isolates
 *       reflective dispatch from per-invalidation proxy construction.</li>
 *   <li>{@code PROXYING_FRESH}: invalidates the cluster's
 *       {@link RelMetadataQuery} on every call, including the per-invalidation
 *       handler-proxy construction cost in
 *       {@code new RelMetadataQuery(proxyingProvider)}.</li>
 * </ul>
 */
@Fork(value = 1, jvmArgsPrepend = "-Xmx2048m")
@Warmup(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Threads(1)
@OutputTimeUnit(TimeUnit.NANOSECONDS)
@BenchmarkMode(Mode.AverageTime)
@State(Scope.Thread)
@SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
public class MetadataBenchmark {

  @Param({"JANINO_WARM", "JANINO_FRESH", "PROXYING_REUSED_MQ", "PROXYING_FRESH"})
  String mode;

  private RelNode plan;
  private RelOptCluster cluster;
  private RexNode selectivityPredicate;
  private RelMetadataQuery reusedMq;
  private boolean reuseMq;

  @Setup(Level.Trial)
  public void setup() {
    SchemaPlus rootSchema = Frameworks.createRootSchema(true);
    addStarSchemaTables(rootSchema);

    RelBuilder relBuilder =
        RelBuilder.create(Frameworks.newConfigBuilder()
            .defaultSchema(rootSchema)
            .build());

    // Build a 5-table star-schema join with filters and aggregation once per trial:
    // sales_fact_1997 JOIN store (country = 'USA')
    //   JOIN time_by_day (year = 1997)
    //   JOIN product
    //   JOIN product_class
    // GROUP BY store_country, the_year, product_family
    relBuilder.scan("sales_fact_1997");
    relBuilder.scan("store")
        .filter(
            relBuilder.equals(
                relBuilder.field("store_country"),
                relBuilder.literal("USA")));
    relBuilder.join(JoinRelType.INNER,
        relBuilder.equals(
            relBuilder.field(2, 0, "store_id"),
            relBuilder.field(2, 1, "store_id")));

    relBuilder.scan("time_by_day")
        .filter(
            relBuilder.equals(
                relBuilder.field("the_year"),
                relBuilder.literal(1997)));
    relBuilder.join(JoinRelType.INNER,
        relBuilder.equals(
            relBuilder.field(2, 0, "time_id"),
            relBuilder.field(2, 1, "time_id")));

    relBuilder.scan("product");
    relBuilder.join(JoinRelType.INNER,
        relBuilder.equals(
            relBuilder.field(2, 0, "product_id"),
            relBuilder.field(2, 1, "product_id")));

    relBuilder.scan("product_class");
    relBuilder.join(JoinRelType.INNER,
        relBuilder.equals(
            relBuilder.field(2, 0, "product_class_id"),
            relBuilder.field(2, 1, "product_class_id")));

    plan = relBuilder
        .aggregate(
            relBuilder.groupKey("store_country", "the_year", "product_family"),
            relBuilder.count(false, "m0", relBuilder.field("product_id")),
            relBuilder.sum(false, "m1", relBuilder.field("store_sales")))
        .build();

    relBuilder.push(plan);
    selectivityPredicate =
        relBuilder.equals(relBuilder.field(0), relBuilder.literal("USA"));
    relBuilder.build();

    cluster = plan.getCluster();
    Supplier<RelMetadataQuery> mqSupplier;
    switch (mode) {
    case "JANINO_WARM":
      RelMetadataQueryBase.THREAD_PROVIDERS.set(JaninoRelMetadataProvider.DEFAULT);
      mqSupplier = RelMetadataQuery::instance;
      reuseMq = true;
      break;
    case "JANINO_FRESH":
      RelMetadataQueryBase.THREAD_PROVIDERS.set(JaninoRelMetadataProvider.DEFAULT);
      mqSupplier = RelMetadataQuery::instance;
      reuseMq = false;
      break;
    case "PROXYING_REUSED_MQ":
      final MetadataHandlerProvider proxyingReused =
          new ProxyingMetadataHandlerProvider(DefaultRelMetadataProvider.INSTANCE);
      mqSupplier = () -> new RelMetadataQuery(proxyingReused);
      reuseMq = true;
      break;
    case "PROXYING_FRESH":
      final MetadataHandlerProvider proxyingFresh =
          new ProxyingMetadataHandlerProvider(DefaultRelMetadataProvider.INSTANCE);
      mqSupplier = () -> new RelMetadataQuery(proxyingFresh);
      reuseMq = false;
      break;
    default:
      throw new IllegalArgumentException("Unknown mode: " + mode);
    }
    cluster.setMetadataQuerySupplier(mqSupplier);
    cluster.invalidateMetadataQuery();

    // Prime the reused RelMetadataQuery instance (populating mq.map for
    // JANINO_WARM and ensuring Janino handlers are compiled before measurement).
    reusedMq = cluster.getMetadataQuery();
    reusedMq.getRowCount(plan);
    reusedMq.getPulledUpPredicates(plan);
    reusedMq.getUniqueKeys(plan);
    reusedMq.getColumnOrigins(plan, 0);
    reusedMq.getSelectivity(plan, selectivityPredicate);
  }

  private RelMetadataQuery currentMq() {
    if (reuseMq) {
      return reusedMq;
    }
    cluster.invalidateMetadataQuery();
    return cluster.getMetadataQuery();
  }

  @Benchmark
  public @Nullable Double getRowCount() {
    return currentMq().getRowCount(plan);
  }

  @Benchmark
  public RelOptPredicateList getPredicates() {
    return currentMq().getPulledUpPredicates(plan);
  }

  @Benchmark
  public @Nullable Set<ImmutableBitSet> getUniqueKeys() {
    return currentMq().getUniqueKeys(plan);
  }

  @Benchmark
  public @Nullable Set<RelColumnOrigin> getColumnOrigins() {
    return currentMq().getColumnOrigins(plan, 0);
  }

  @Benchmark
  public @Nullable Double getSelectivity() {
    return currentMq().getSelectivity(plan, selectivityPredicate);
  }

  private static void addStarSchemaTables(SchemaPlus rootSchema) {
    rootSchema.add("store", new AbstractTable() {
      @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
        return typeFactory.builder()
            .add("store_id", SqlTypeName.INTEGER)
            .add("store_country", SqlTypeName.VARCHAR, 30)
            .add("store_name", SqlTypeName.VARCHAR, 30)
            .build();
      }

      @Override public Statistic getStatistic() {
        return Statistics.of(24d, ImmutableList.of(ImmutableBitSet.of(0)));
      }
    });

    rootSchema.add("time_by_day", new AbstractTable() {
      @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
        return typeFactory.builder()
            .add("time_id", SqlTypeName.INTEGER)
            .add("the_year", SqlTypeName.INTEGER)
            .add("the_month", SqlTypeName.VARCHAR, 20)
            .build();
      }

      @Override public Statistic getStatistic() {
        return Statistics.of(730d, ImmutableList.of(ImmutableBitSet.of(0)));
      }
    });

    rootSchema.add("product_class", new AbstractTable() {
      @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
        return typeFactory.builder()
            .add("product_class_id", SqlTypeName.INTEGER)
            .add("product_family", SqlTypeName.VARCHAR, 30)
            .add("product_department", SqlTypeName.VARCHAR, 30)
            .build();
      }

      @Override public Statistic getStatistic() {
        return Statistics.of(110d, ImmutableList.of(ImmutableBitSet.of(0)));
      }
    });

    rootSchema.add("product", new AbstractTable() {
      @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
        return typeFactory.builder()
            .add("product_id", SqlTypeName.INTEGER)
            .add("product_class_id", SqlTypeName.INTEGER)
            .add("product_name", SqlTypeName.VARCHAR, 60)
            .build();
      }

      @Override public Statistic getStatistic() {
        return Statistics.of(1560d, ImmutableList.of(ImmutableBitSet.of(0)));
      }
    });

    rootSchema.add("sales_fact_1997", new AbstractTable() {
      @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
        return typeFactory.builder()
            .add("product_id", SqlTypeName.INTEGER)
            .add("time_id", SqlTypeName.INTEGER)
            .add("store_id", SqlTypeName.INTEGER)
            .add("store_sales", SqlTypeName.DOUBLE)
            .add("unit_sales", SqlTypeName.DOUBLE)
            .build();
      }

      @Override public Statistic getStatistic() {
        return Statistics.of(86837d, ImmutableList.of());
      }
    });
  }

  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(MetadataBenchmark.class.getName())
        .detectJvmArgs()
        .build();
    new Runner(opt).run();
  }
}
