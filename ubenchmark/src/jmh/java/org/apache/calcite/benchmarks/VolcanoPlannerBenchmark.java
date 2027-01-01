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
import org.apache.calcite.adapter.enumerable.EnumerableConvention;
import org.apache.calcite.adapter.enumerable.EnumerableRules;
import org.apache.calcite.adapter.java.AbstractQueryableTable;
import org.apache.calcite.config.CalciteConnectionConfig;
import org.apache.calcite.jdbc.CalciteSchema;
import org.apache.calcite.jdbc.JavaTypeFactoryImpl;
import org.apache.calcite.linq4j.Linq4j;
import org.apache.calcite.linq4j.QueryProvider;
import org.apache.calcite.linq4j.Queryable;
import org.apache.calcite.plan.ConventionTraitDef;
import org.apache.calcite.plan.RelOptCluster;
import org.apache.calcite.plan.RelOptRule;
import org.apache.calcite.plan.RelOptUtil;
import org.apache.calcite.plan.RelTraitSet;
import org.apache.calcite.plan.hep.HepPlanner;
import org.apache.calcite.plan.hep.HepProgram;
import org.apache.calcite.plan.hep.HepProgramBuilder;
import org.apache.calcite.plan.volcano.VolcanoPlanner;
import org.apache.calcite.prepare.CalciteCatalogReader;
import org.apache.calcite.rel.RelCollationTraitDef;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.rules.CoreRules;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.rex.RexExecutorImpl;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.Statistic;
import org.apache.calcite.schema.Statistics;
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
import org.apache.calcite.tools.Programs;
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

import java.util.LinkedHashMap;
import java.util.Map;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks cost-based optimization with {@link VolcanoPlanner} over
 * realistic logical query plans.
 *
 * <p>SQL parsing, validation, and SQL-to-RelNode conversion happen once per
 * trial in {@link #setup()}, so {@link #optimize()} isolates rule registration,
 * memo exploration, cost evaluation, and best-plan extraction.
 */
@Fork(1)
@Warmup(iterations = 10, time = 2, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 2, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MILLISECONDS)
@State(Scope.Thread)
@Threads(1)
@SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
public class VolcanoPlannerBenchmark {

  @Param({"STAR_JOIN", "MULTI_JOIN_AGG", "CORRELATED_SUBQUERY", "UNION_AGG"})
  String queryShape;

  private VolcanoPlanner planner;
  private RelOptCluster cluster;
  private RelNode logicalRoot;
  private RelTraitSet desiredTraits;

  /**
   * Builds the star-schema catalog and converts the selected query shape to a
   * logical {@link RelNode} once per trial.
   */
  @Setup(Level.Trial)
  public void setup() throws SqlParseException {
    final JavaTypeFactoryImpl typeFactory = new JavaTypeFactoryImpl();
    final SchemaPlus rootSchema = Frameworks.createRootSchema(true);
    final SchemaPlus schema = rootSchema.add("bench", Frameworks.createRootSchema(false));
    addStarSchemaTables(schema);

    planner = new VolcanoPlanner();
    planner.addRelTraitDef(ConventionTraitDef.INSTANCE);
    planner.addRelTraitDef(RelCollationTraitDef.INSTANCE);
    planner.setExecutor(new RexExecutorImpl(DataContexts.EMPTY));

    cluster = RelOptCluster.create(planner, new RexBuilder(typeFactory));
    desiredTraits = cluster.traitSet().replace(EnumerableConvention.INSTANCE);

    final CalciteCatalogReader catalogReader =
        new CalciteCatalogReader(
            CalciteSchema.from(rootSchema),
            ImmutableList.of("bench"),
            typeFactory,
            CalciteConnectionConfig.DEFAULT);

    final SqlValidator validator =
        SqlValidatorUtil.newValidator(
            SqlStdOperatorTable.instance(),
            catalogReader,
            typeFactory,
            SqlValidator.Config.DEFAULT);

    final SqlParser parser = SqlParser.create(sqlFor(queryShape), SqlParser.Config.DEFAULT);
    final SqlNode validated = validator.validate(parser.parseStmt());

    final boolean isCorrelated = "CORRELATED_SUBQUERY".equals(queryShape);
    final SqlToRelConverter.Config config = SqlToRelConverter.config()
        .withTrimUnusedFields(true)
        .withExpand(!isCorrelated)
        .withDecorrelationEnabled(!isCorrelated);

    final SqlToRelConverter converter =
        new SqlToRelConverter(
            (rowType, queryString, schemaPath, viewPath) -> {
              throw new UnsupportedOperationException("cannot expand view");
            },
            validator,
            catalogReader,
            cluster,
            StandardConvertletTable.INSTANCE,
            config);

    RelNode rel = converter.convertQuery(validated, false, true).project();
    if (isCorrelated) {
      final HepProgram subQueryProgram = new HepProgramBuilder()
          .addRuleCollection(
              ImmutableList.of(
                  CoreRules.FILTER_SUB_QUERY_TO_CORRELATE,
                  CoreRules.PROJECT_SUB_QUERY_TO_CORRELATE,
                  CoreRules.JOIN_SUB_QUERY_TO_CORRELATE))
          .build();
      final HepPlanner hepPlanner = new HepPlanner(subQueryProgram);
      hepPlanner.setRoot(rel);
      rel = hepPlanner.findBestExp();
    }
    logicalRoot = rel;

    // Sanity check once during setup that the plan optimizes cleanly to Enumerable.
    final RelNode physical = optimize();
    if (physical.getConvention() != EnumerableConvention.INSTANCE) {
      throw new IllegalStateException(
          "Expected EnumerableConvention output for " + queryShape
              + ", got " + physical.getConvention());
    }
  }

  /**
   * Optimizes the pre-built logical plan with {@link VolcanoPlanner} and
   * returns the best physical {@link RelNode}.
   */
  @Benchmark
  public RelNode optimize() {
    planner.clear();
    cluster.invalidateMetadataQuery();
    RelOptUtil.registerAbstractRules(planner);
    for (RelOptRule rule : Programs.RULE_SET) {
      planner.addRule(rule);
    }
    for (RelOptRule rule : EnumerableRules.ENUMERABLE_RULES) {
      planner.addRule(rule);
    }
    final RelNode rootWithTraits =
        logicalRoot.getTraitSet().equals(desiredTraits)
            ? logicalRoot
            : planner.changeTraits(logicalRoot, desiredTraits);
    planner.setRoot(rootWithTraits);
    return planner.findBestExp();
  }

  private static String sqlFor(String shape) {
    switch (shape) {
    case "STAR_JOIN":
      return "SELECT c.region, p.category, st.country, d.yr,\n"
          + "       COUNT(*) AS cnt, SUM(s.amount) AS total_amount\n"
          + "FROM sales s\n"
          + "JOIN customers c ON s.cust_id = c.cust_id\n"
          + "JOIN products p ON s.prod_id = p.prod_id\n"
          + "JOIN stores st ON s.store_id = st.store_id\n"
          + "JOIN dates d ON s.date_id = d.date_id\n"
          + "WHERE st.country = 'USA' AND d.yr >= 2024 AND p.price > 20.0E0\n"
          + "GROUP BY c.region, p.category, st.country, d.yr";
    case "MULTI_JOIN_AGG":
      return "SELECT p.category, st.city,\n"
          + "       SUM(s.amount - s.discount) AS net_sales, AVG(s.qty) AS avg_qty\n"
          + "FROM sales s\n"
          + "JOIN products p ON s.prod_id = p.prod_id AND s.amount > p.price\n"
          + "JOIN stores st ON s.store_id = st.store_id AND st.store_type = 'RETAIL'\n"
          + "JOIN customers c ON s.cust_id = c.cust_id AND c.tier >= 2\n"
          + "WHERE s.qty > 0\n"
          + "GROUP BY p.category, st.city\n"
          + "HAVING SUM(s.amount - s.discount) > 1000.0E0\n"
          + "ORDER BY net_sales DESC\n"
          + "FETCH NEXT 20 ROWS ONLY";
    case "CORRELATED_SUBQUERY":
      return "SELECT c.cust_id, c.region\n"
          + "FROM customers c\n"
          + "WHERE c.tier >= 2\n"
          + "  AND EXISTS (\n"
          + "    SELECT 1 FROM sales s\n"
          + "    JOIN products p ON s.prod_id = p.prod_id\n"
          + "    WHERE s.cust_id = c.cust_id\n"
          + "      AND p.category = 'ELECTRONICS'\n"
          + "      AND s.amount > 100.0E0\n"
          + "  )";
    case "UNION_AGG":
      return "SELECT region, category, SUM(amount) AS total_amount, COUNT(*) AS cnt\n"
          + "FROM (\n"
          + "  SELECT c.region, p.category, s.amount\n"
          + "  FROM sales s\n"
          + "  JOIN customers c ON s.cust_id = c.cust_id\n"
          + "  JOIN products p ON s.prod_id = p.prod_id\n"
          + "  WHERE s.date_id >= 100 AND s.amount > 50.0E0\n"
          + "  UNION ALL\n"
          + "  SELECT c.region, p.category, s.amount\n"
          + "  FROM sales s\n"
          + "  JOIN customers c ON s.cust_id = c.cust_id\n"
          + "  JOIN products p ON s.prod_id = p.prod_id\n"
          + "  WHERE s.date_id < 100 AND s.discount > 5.0E0\n"
          + "  UNION ALL\n"
          + "  SELECT c.region, p.category, s.amount\n"
          + "  FROM sales s\n"
          + "  JOIN customers c ON s.cust_id = c.cust_id\n"
          + "  JOIN products p ON s.prod_id = p.prod_id\n"
          + "  WHERE s.qty > 10 AND p.price > 100.0E0\n"
          + ") u\n"
          + "GROUP BY region, category\n"
          + "ORDER BY total_amount DESC";
    default:
      throw new IllegalArgumentException("Unknown queryShape: " + shape);
    }
  }

  private static void addStarSchemaTables(SchemaPlus schema) {
    Map<String, SqlTypeName> salesCols = new LinkedHashMap<>();
    salesCols.put("SALE_ID", SqlTypeName.INTEGER);
    salesCols.put("CUST_ID", SqlTypeName.INTEGER);
    salesCols.put("PROD_ID", SqlTypeName.INTEGER);
    salesCols.put("STORE_ID", SqlTypeName.INTEGER);
    salesCols.put("DATE_ID", SqlTypeName.INTEGER);
    salesCols.put("QTY", SqlTypeName.INTEGER);
    salesCols.put("AMOUNT", SqlTypeName.DOUBLE);
    salesCols.put("DISCOUNT", SqlTypeName.DOUBLE);
    schema.add("SALES", new StatsQueryableTable(salesCols, 100_000d));

    Map<String, SqlTypeName> customerCols = new LinkedHashMap<>();
    customerCols.put("CUST_ID", SqlTypeName.INTEGER);
    customerCols.put("REGION", SqlTypeName.VARCHAR);
    customerCols.put("TIER", SqlTypeName.INTEGER);
    customerCols.put("AGE", SqlTypeName.INTEGER);
    schema.add("CUSTOMERS", new StatsQueryableTable(customerCols, 5_000d));

    Map<String, SqlTypeName> productCols = new LinkedHashMap<>();
    productCols.put("PROD_ID", SqlTypeName.INTEGER);
    productCols.put("CATEGORY", SqlTypeName.VARCHAR);
    productCols.put("BRAND", SqlTypeName.VARCHAR);
    productCols.put("PRICE", SqlTypeName.DOUBLE);
    schema.add("PRODUCTS", new StatsQueryableTable(productCols, 2_000d));

    Map<String, SqlTypeName> storeCols = new LinkedHashMap<>();
    storeCols.put("STORE_ID", SqlTypeName.INTEGER);
    storeCols.put("COUNTRY", SqlTypeName.VARCHAR);
    storeCols.put("CITY", SqlTypeName.VARCHAR);
    storeCols.put("STORE_TYPE", SqlTypeName.VARCHAR);
    schema.add("STORES", new StatsQueryableTable(storeCols, 200d));

    Map<String, SqlTypeName> dateCols = new LinkedHashMap<>();
    dateCols.put("DATE_ID", SqlTypeName.INTEGER);
    dateCols.put("YR", SqlTypeName.INTEGER);
    dateCols.put("QTR", SqlTypeName.INTEGER);
    dateCols.put("MTH", SqlTypeName.INTEGER);
    schema.add("DATES", new StatsQueryableTable(dateCols, 1_000d));
  }

  /**
   * In-memory queryable table with fixed schema and row-count statistics for
   * Enumerable planning benchmarks.
   */
  private static final class StatsQueryableTable extends AbstractQueryableTable {
    private final Map<String, SqlTypeName> columns;
    private final Statistic statistic;

    StatsQueryableTable(Map<String, SqlTypeName> columns, double rowCount) {
      super(Object[].class);
      this.columns = columns;
      this.statistic = Statistics.of(rowCount, ImmutableList.of(ImmutableBitSet.of(0)));
    }

    @SuppressWarnings("unchecked")
    @Override public <T> Queryable<T> asQueryable(QueryProvider queryProvider,
        SchemaPlus schema, String tableName) {
      return (Queryable<T>) Linq4j.emptyEnumerable().asQueryable();
    }

    @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
      RelDataTypeFactory.Builder builder = typeFactory.builder();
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
   * Runs this benchmark standalone.
   */
  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(VolcanoPlannerBenchmark.class.getSimpleName())
        .detectJvmArgs()
        .build();
    new Runner(opt).run();
  }
}
