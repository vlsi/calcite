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
import org.apache.calcite.config.CalciteConnectionConfig;
import org.apache.calcite.jdbc.CalciteSchema;
import org.apache.calcite.jdbc.JavaTypeFactoryImpl;
import org.apache.calcite.plan.ConventionTraitDef;
import org.apache.calcite.plan.RelOptCluster;
import org.apache.calcite.plan.RelOptMaterialization;
import org.apache.calcite.plan.RelOptUtil;
import org.apache.calcite.plan.hep.HepMatchOrder;
import org.apache.calcite.plan.hep.HepPlanner;
import org.apache.calcite.plan.hep.HepProgram;
import org.apache.calcite.plan.hep.HepProgramBuilder;
import org.apache.calcite.plan.volcano.VolcanoPlanner;
import org.apache.calcite.prepare.CalciteCatalogReader;
import org.apache.calcite.rel.RelCollationTraitDef;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.core.RelFactories;
import org.apache.calcite.rel.rules.CoreRules;
import org.apache.calcite.rel.rules.MultiJoin;
import org.apache.calcite.rel.rules.materialize.MaterializedViewRules;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.rex.RexExecutorImpl;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.Statistic;
import org.apache.calcite.schema.Statistics;
import org.apache.calcite.schema.impl.AbstractTable;
import org.apache.calcite.sql.SqlNode;
import org.apache.calcite.sql.fun.SqlStdOperatorTable;
import org.apache.calcite.sql.parser.SqlParseException;
import org.apache.calcite.sql.parser.SqlParser;
import org.apache.calcite.sql.type.SqlTypeName;
import org.apache.calcite.sql.validate.SqlValidator;
import org.apache.calcite.sql.validate.SqlValidatorUtil;
import org.apache.calcite.sql2rel.SqlToRelConverter;
import org.apache.calcite.sql2rel.StandardConvertletTable;
import org.apache.calcite.tools.Frameworks;
import org.apache.calcite.tools.RelBuilder;
import org.apache.calcite.util.ImmutableBitSet;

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

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks heuristic join reordering ({@link CoreRules#JOIN_TO_MULTI_JOIN}
 * + {@link CoreRules#MULTI_JOIN_OPTIMIZE}) and materialized view rewriting
 * ({@link MaterializedViewRules}).
 */
@Fork(1)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MILLISECONDS)
@Threads(1)
public class JoinReorderAndMvBenchmark {

  /**
   * Benchmark state for multi-table heuristic join order optimization.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class JoinOrderState {
    private static final double[] ROW_COUNTS = {
        100_000d, 500d, 50_000d, 200d, 25_000d,
        1_000d, 10_000d, 300d, 75_000d, 150d
    };

    @Param({"5", "10"})
    int tableCount;

    RelOptCluster cluster;
    RelNode root;
    HepProgram program;

    /**
     * Builds a multi-table schema with distinct cardinalities and a combined
     * star/chain join plan once per trial.
     */
    @Setup(Level.Trial)
    public void setup() throws SqlParseException {
      final JavaTypeFactoryImpl typeFactory = new JavaTypeFactoryImpl();
      final SchemaPlus rootSchema = Frameworks.createRootSchema(true);
      final SchemaPlus schema = rootSchema.add("joinbench", Frameworks.createRootSchema(false));

      for (int i = 0; i < tableCount; i++) {
        final Map<String, SqlTypeName> cols = new LinkedHashMap<>();
        cols.put("ID", SqlTypeName.INTEGER);
        cols.put("FK", SqlTypeName.INTEGER);
        cols.put("VAL", SqlTypeName.INTEGER);
        if (i == 0) {
          for (int j = 1; j < tableCount; j++) {
            cols.put("D" + j, SqlTypeName.INTEGER);
          }
        }
        final double rows = ROW_COUNTS[i % ROW_COUNTS.length];
        schema.add("T" + i, new StatsTable(cols, rows));
      }

      cluster = createCluster(typeFactory);
      root = sqlToRel(cluster, rootSchema, "joinbench", typeFactory, buildJoinSql(tableCount));
      program = new HepProgramBuilder()
          .addRuleInstance(CoreRules.FILTER_INTO_JOIN)
          .addMatchOrder(HepMatchOrder.BOTTOM_UP)
          .addRuleInstance(CoreRules.JOIN_TO_MULTI_JOIN)
          .addRuleInstance(CoreRules.MULTI_JOIN_OPTIMIZE)
          .build();

      // Verify once during setup that LoptOptimizeJoinRule expands MultiJoin
      // and actually reorders the initial left-deep join tree.
      final RelNode optimized = runJoinOrder(this);
      if (containsMultiJoin(optimized)) {
        throw new IllegalStateException(
            "Expected MultiJoin to be expanded for tableCount=" + tableCount
                + ", got:\n"
                + RelOptUtil.toString(optimized));
      }
      if (RelOptUtil.toString(optimized).equals(RelOptUtil.toString(root))) {
        throw new IllegalStateException(
            "Expected join order to change for tableCount=" + tableCount);
      }
    }

    private static String buildJoinSql(int count) {
      final StringBuilder sb = new StringBuilder();
      sb.append("SELECT t0.id");
      for (int i = 1; i < count; i++) {
        sb.append(String.format(Locale.ROOT, ", t%d.val AS v%d", i, i));
      }
      sb.append("\nFROM t0\n");
      for (int i = 1; i < count; i++) {
        if (i % 2 == 1) {
          // Star edge to central fact table t0.
          sb.append(String.format(Locale.ROOT, "JOIN t%d ON t0.d%d = t%d.id\n", i, i, i));
        } else {
          // Chain edge to previous table plus star edge to t0.
          sb.append(
              String.format(Locale.ROOT,
                  "JOIN t%d ON t%d.fk = t%d.id AND t0.d%d = t%d.id\n",
                  i, i, i - 1, i, i));
        }
      }
      sb.append("WHERE t0.val > 10");
      for (int i = 1; i < count; i++) {
        if (i % 2 == 1) {
          sb.append(String.format(Locale.ROOT, " AND t%d.val < %d", i, 100 + i * 10));
        }
      }
      return sb.toString();
    }
  }

  /**
   * Benchmark state for materialized view matching and rewriting.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class MaterializedViewState {
    @Param({"5", "20"})
    int viewCount;

    RelOptCluster cluster;
    RelNode queryRel;
    List<RelOptMaterialization> materializations;
    HepProgram program;

    /**
     * Builds the base tables, target SPJG query, and {@code viewCount}
     * candidate materialized views (1 matching, the rest non-matching or
     * partial) once per trial.
     */
    @Setup(Level.Trial)
    public void setup() throws SqlParseException {
      final JavaTypeFactoryImpl typeFactory = new JavaTypeFactoryImpl();
      final SchemaPlus rootSchema = Frameworks.createRootSchema(true);
      final SchemaPlus schema = rootSchema.add("mvbench", Frameworks.createRootSchema(false));
      addMvBaseTables(schema);

      cluster = createCluster(typeFactory);
      final String querySql =
          "SELECT d.dept_id, p.category, COUNT(*) AS cnt, SUM(s.amount) AS total_amount\n"
              + "FROM sales s\n"
              + "JOIN products p ON s.prod_id = p.prod_id\n"
              + "JOIN depts d ON s.dept_id = d.dept_id\n"
              + "WHERE s.yr = 2025 AND s.amount > 100\n"
              + "GROUP BY d.dept_id, p.category";
      queryRel = sqlToRel(cluster, rootSchema, "mvbench", typeFactory, querySql);

      materializations = new ArrayList<>(viewCount);
      for (int i = 0; i < viewCount; i++) {
        final String mvName = "MV_" + i;
        final String mvSql =
            (i == viewCount - 1) ? matchingMvSql() : nonMatchingMvSql(i);
        final RelNode mvQueryRel =
            sqlToRel(cluster, rootSchema, "mvbench", typeFactory, mvSql);
        schema.add(mvName, new FixedRowTypeTable(mvQueryRel.getRowType(), 500d));

        final CalciteCatalogReader mvCatalog =
            new CalciteCatalogReader(
                CalciteSchema.from(rootSchema),
                ImmutableList.of("mvbench"),
                typeFactory,
                CalciteConnectionConfig.DEFAULT);
        final RelBuilder relBuilder =
            RelFactories.LOGICAL_BUILDER.create(cluster, mvCatalog);
        final RelNode tableRel = relBuilder.scan(mvName).build();
        materializations.add(
            new RelOptMaterialization(tableRel, mvQueryRel, null,
                ImmutableList.of("mvbench", mvName)));
      }

      program = new HepProgramBuilder()
          .addRuleCollection(
              ImmutableList.of(
                  MaterializedViewRules.PROJECT_AGGREGATE,
                  MaterializedViewRules.AGGREGATE,
                  MaterializedViewRules.PROJECT_JOIN,
                  MaterializedViewRules.JOIN,
                  MaterializedViewRules.PROJECT_FILTER,
                  MaterializedViewRules.FILTER))
          .build();

      // Verify once during setup that the matching MV actually rewrites the query.
      final RelNode rewritten = runMvRewrite(this);
      final String expectedName = "MV_" + (viewCount - 1);
      if (!RelOptUtil.toString(rewritten).contains(expectedName)) {
        throw new IllegalStateException(
            "Expected materialized view " + expectedName + " to be matched, got:\n"
                + RelOptUtil.toString(rewritten));
      }
    }

    private static String matchingMvSql() {
      return "SELECT d.dept_id, p.category, s.yr,\n"
          + "       COUNT(*) AS cnt, SUM(s.amount) AS total_amount\n"
          + "FROM sales s\n"
          + "JOIN products p ON s.prod_id = p.prod_id\n"
          + "JOIN depts d ON s.dept_id = d.dept_id\n"
          + "WHERE s.amount > 100\n"
          + "GROUP BY d.dept_id, p.category, s.yr";
    }

    private static String nonMatchingMvSql(int index) {
      switch (index % 3) {
      case 0:
        // Disjoint year filter (exercises predicate containment checks).
        return String.format(Locale.ROOT,
            "SELECT d.dept_id, p.category, COUNT(*) AS cnt, SUM(s.amount) AS total_amount\n"
                + "FROM sales s\n"
                + "JOIN products p ON s.prod_id = p.prod_id\n"
                + "JOIN depts d ON s.dept_id = d.dept_id\n"
                + "WHERE s.yr = %d AND s.amount > 50\n"
                + "GROUP BY d.dept_id, p.category",
            2000 + index);
      case 1:
        // Stricter amount threshold that cannot cover s.amount > 100.
        return String.format(Locale.ROOT,
            "SELECT d.dept_id, p.category, s.yr, COUNT(*) AS cnt, SUM(s.amount) AS total_amount\n"
                + "FROM sales s\n"
                + "JOIN products p ON s.prod_id = p.prod_id\n"
                + "JOIN depts d ON s.dept_id = d.dept_id\n"
                + "WHERE s.amount > %d\n"
                + "GROUP BY d.dept_id, p.category, s.yr",
            200 + index * 50);
      default:
        // Coarser grouping (missing p.category, cannot satisfy query grouping).
        return String.format(Locale.ROOT,
            "SELECT d.dept_id, d.region, COUNT(*) AS cnt, SUM(s.amount) AS total_amount\n"
                + "FROM sales s\n"
                + "JOIN products p ON s.prod_id = p.prod_id\n"
                + "JOIN depts d ON s.dept_id = d.dept_id\n"
                + "WHERE s.amount > %d\n"
                + "GROUP BY d.dept_id, d.region",
            10 + index);
      }
    }

    private static void addMvBaseTables(SchemaPlus schema) {
      final Map<String, SqlTypeName> salesCols = new LinkedHashMap<>();
      salesCols.put("SALE_ID", SqlTypeName.INTEGER);
      salesCols.put("PROD_ID", SqlTypeName.INTEGER);
      salesCols.put("DEPT_ID", SqlTypeName.INTEGER);
      salesCols.put("YR", SqlTypeName.INTEGER);
      salesCols.put("AMOUNT", SqlTypeName.INTEGER);
      schema.add("SALES", new StatsTable(salesCols, 100_000d));

      final Map<String, SqlTypeName> prodCols = new LinkedHashMap<>();
      prodCols.put("PROD_ID", SqlTypeName.INTEGER);
      prodCols.put("CATEGORY", SqlTypeName.VARCHAR);
      prodCols.put("PRICE", SqlTypeName.INTEGER);
      schema.add("PRODUCTS", new StatsTable(prodCols, 2_000d));

      final Map<String, SqlTypeName> deptCols = new LinkedHashMap<>();
      deptCols.put("DEPT_ID", SqlTypeName.INTEGER);
      deptCols.put("REGION", SqlTypeName.VARCHAR);
      schema.add("DEPTS", new StatsTable(deptCols, 100d));
    }
  }

  /**
   * Runs heuristic join order optimization via {@code LoptOptimizeJoinRule}.
   */
  @Benchmark
  public RelNode optimizeJoinOrder(JoinOrderState state) {
    return runJoinOrder(state);
  }

  private static RelNode runJoinOrder(JoinOrderState state) {
    state.cluster.invalidateMetadataQuery();
    final HepPlanner planner = new HepPlanner(state.program);
    planner.setRoot(state.root);
    return planner.findBestExp();
  }

  private static boolean containsMultiJoin(RelNode node) {
    if (node instanceof MultiJoin) {
      return true;
    }
    for (RelNode input : node.getInputs()) {
      if (containsMultiJoin(input)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Runs materialized view matching and rewriting against the registered
   * candidate views.
   */
  @Benchmark
  public RelNode materializedViewRewrite(MaterializedViewState state) {
    return runMvRewrite(state);
  }

  private static RelNode runMvRewrite(MaterializedViewState state) {
    state.cluster.invalidateMetadataQuery();
    final HepPlanner planner = new HepPlanner(state.program);
    for (RelOptMaterialization materialization : state.materializations) {
      planner.addMaterialization(materialization);
    }
    planner.setRoot(state.queryRel);
    return planner.findBestExp();
  }

  private static RelOptCluster createCluster(JavaTypeFactoryImpl typeFactory) {
    final VolcanoPlanner planner = new VolcanoPlanner();
    planner.addRelTraitDef(ConventionTraitDef.INSTANCE);
    planner.addRelTraitDef(RelCollationTraitDef.INSTANCE);
    planner.setExecutor(new RexExecutorImpl(DataContexts.EMPTY));
    return RelOptCluster.create(planner, new RexBuilder(typeFactory));
  }

  private static RelNode sqlToRel(RelOptCluster cluster, SchemaPlus rootSchema,
      String schemaName, JavaTypeFactoryImpl typeFactory, String sql)
      throws SqlParseException {
    final CalciteCatalogReader catalogReader =
        new CalciteCatalogReader(
            CalciteSchema.from(rootSchema),
            ImmutableList.of(schemaName),
            typeFactory,
            CalciteConnectionConfig.DEFAULT);
    final SqlValidator validator =
        SqlValidatorUtil.newValidator(
            SqlStdOperatorTable.instance(),
            catalogReader,
            typeFactory,
            SqlValidator.Config.DEFAULT);
    final SqlParser parser = SqlParser.create(sql, SqlParser.Config.DEFAULT);
    final SqlNode validated = validator.validate(parser.parseStmt());
    final SqlToRelConverter converter =
        new SqlToRelConverter(
            (rowType, queryString, schemaPath, viewPath) -> {
              throw new UnsupportedOperationException("cannot expand view");
            },
            validator,
            catalogReader,
            cluster,
            StandardConvertletTable.INSTANCE,
            SqlToRelConverter.config().withTrimUnusedFields(true));
    return converter.convertQuery(validated, false, true).project();
  }

  /**
   * Logical table with fixed column types and row-count statistics.
   */
  private static final class StatsTable extends AbstractTable {
    private final Map<String, SqlTypeName> columns;
    private final Statistic statistic;

    StatsTable(Map<String, SqlTypeName> columns, double rowCount) {
      this.columns = columns;
      this.statistic = Statistics.of(rowCount, ImmutableList.of(ImmutableBitSet.of(0)));
    }

    @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
      final RelDataTypeFactory.Builder builder = typeFactory.builder();
      for (Map.Entry<String, SqlTypeName> entry : columns.entrySet()) {
        builder.add(entry.getKey(), entry.getValue());
      }
      return builder.build();
    }

    @Override public Statistic getStatistic() {
      return statistic;
    }
  }

  /**
   * Logical table whose row type is copied from a materialized view query.
   */
  private static final class FixedRowTypeTable extends AbstractTable {
    private final RelDataType rowType;
    private final Statistic statistic;

    FixedRowTypeTable(RelDataType rowType, double rowCount) {
      this.rowType = rowType;
      this.statistic = Statistics.of(rowCount, ImmutableList.of());
    }

    @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
      return typeFactory.copyType(rowType);
    }

    @Override public Statistic getStatistic() {
      return statistic;
    }
  }

  /**
   * Runs this benchmark standalone.
   */
  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(JoinReorderAndMvBenchmark.class.getSimpleName())
        .detectJvmArgs()
        .build();
    new Runner(opt).run();
  }
}
