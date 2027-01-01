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

import org.apache.calcite.adapter.java.JavaTypeFactory;
import org.apache.calcite.config.CalciteConnectionConfig;
import org.apache.calcite.jdbc.CalciteSchema;
import org.apache.calcite.jdbc.JavaTypeFactoryImpl;
import org.apache.calcite.plan.ConventionTraitDef;
import org.apache.calcite.plan.RelOptCluster;
import org.apache.calcite.plan.RelOptTable;
import org.apache.calcite.plan.volcano.VolcanoPlanner;
import org.apache.calcite.prepare.CalciteCatalogReader;
import org.apache.calcite.rel.RelCollationTraitDef;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.RelRoot;
import org.apache.calcite.rel.rel2sql.RelToSqlConverter;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rel.type.RelDataTypeSystem;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.impl.AbstractSchema;
import org.apache.calcite.schema.impl.AbstractTable;
import org.apache.calcite.sql.SqlCall;
import org.apache.calcite.sql.SqlDataTypeSpec;
import org.apache.calcite.sql.SqlDialect;
import org.apache.calcite.sql.SqlDynamicParam;
import org.apache.calcite.sql.SqlIdentifier;
import org.apache.calcite.sql.SqlIntervalQualifier;
import org.apache.calcite.sql.SqlLiteral;
import org.apache.calcite.sql.SqlNode;
import org.apache.calcite.sql.SqlNodeList;
import org.apache.calcite.sql.SqlOperatorTable;
import org.apache.calcite.sql.fun.SqlStdOperatorTable;
import org.apache.calcite.sql.parser.SqlParseException;
import org.apache.calcite.sql.parser.SqlParser;
import org.apache.calcite.sql.parser.babel.SqlBabelParserImpl;
import org.apache.calcite.sql.type.SqlTypeName;
import org.apache.calcite.sql.util.SqlShuttle;
import org.apache.calcite.sql.validate.SqlValidator;
import org.apache.calcite.sql.validate.SqlValidatorUtil;
import org.apache.calcite.sql2rel.SqlToRelConverter;
import org.apache.calcite.sql2rel.StandardConvertletTable;
import org.apache.calcite.tools.Frameworks;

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
import org.openjdk.jmh.infra.Blackhole;
import org.openjdk.jmh.profile.GCProfiler;
import org.openjdk.jmh.runner.Runner;
import org.openjdk.jmh.runner.RunnerException;
import org.openjdk.jmh.runner.options.Options;
import org.openjdk.jmh.runner.options.OptionsBuilder;

import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

import static java.util.Objects.requireNonNull;

/**
 * Benchmarks Calcite's SQL front-end and back-end pipeline stages in isolation
 * over a curated analytical SQL corpus (CTEs, multi-table joins, aggregations,
 * GROUPING SETS, window functions, CASE expressions, correlated and uncorrelated
 * subqueries, UNION ALL, and ORDER BY / FETCH FIRST).
 *
 * <p>Each benchmark method measures a single pipeline stage by pre-computing
 * the inputs from earlier stages:
 * <ul>
 *   <li>{@link #parseCorpus}: SQL text to {@link SqlNode} via {@link SqlParser}
 *       (core and Babel grammars).</li>
 *   <li>{@link #validateCorpus}: deep-copied {@link SqlNode} to validated
 *       {@link SqlNode} via a fresh {@link SqlValidator}.</li>
 *   <li>{@link #sqlToRelCorpus}: validated {@link SqlNode} to {@link RelNode}
 *       via {@link SqlToRelConverter}. Fresh validators and validated ASTs are
 *       prepared in {@link Setup @Setup(Level.Invocation)} so repeated
 *       conversions do not grow {@code SqlValidatorImpl.nodeToTypeMap}; note
 *       that {@code Level.Invocation} setup allocations are included in JMH
 *       {@code -prof gc}'s {@code gc.alloc.rate.norm} metric.</li>
 *   <li>{@link #relToSqlCorpus}: {@link RelNode} back to dialect-specific SQL
 *       via {@link RelToSqlConverter}.</li>
 * </ul>
 */
@Fork(1)
@Warmup(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MILLISECONDS)
@Threads(1)
public class SqlPipelineCorpusBenchmark {

  /** Curated analytical SQL corpus modeled after TPC-H reporting workloads. */
  static final ImmutableList<String> CORPUS =
      ImmutableList.of(
          // Q1: Pricing summary report (multi-aggregate + arithmetic + date predicate)
          "SELECT l_returnflag, l_linestatus,\n"
              + "  SUM(l_quantity) AS sum_qty,\n"
              + "  SUM(l_extendedprice) AS sum_base_price,\n"
              + "  SUM(l_extendedprice * (1 - l_discount)) AS sum_disc_price,\n"
              + "  SUM(l_extendedprice * (1 - l_discount) * (1 + l_tax)) AS sum_charge,\n"
              + "  AVG(l_quantity) AS avg_qty,\n"
              + "  AVG(l_extendedprice) AS avg_price,\n"
              + "  COUNT(*) AS count_order\n"
              + "FROM lineitem\n"
              + "WHERE l_shipdate <= DATE '1998-09-02'\n"
              + "GROUP BY l_returnflag, l_linestatus\n"
              + "ORDER BY l_returnflag, l_linestatus",

          // Q2: Shipping priority (3-way join + GROUP BY + ORDER BY + FETCH FIRST)
          "SELECT l.l_orderkey,\n"
              + "  SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue,\n"
              + "  o.o_orderdate, o.o_shippriority\n"
              + "FROM customer c\n"
              + "INNER JOIN orders o ON c.c_custkey = o.o_custkey\n"
              + "INNER JOIN lineitem l ON l.l_orderkey = o.o_orderkey\n"
              + "WHERE c.c_mktsegment = 'BUILDING'\n"
              + "  AND o.o_orderdate < DATE '1995-03-15'\n"
              + "  AND l.l_shipdate > DATE '1995-03-15'\n"
              + "GROUP BY l.l_orderkey, o.o_orderdate, o.o_shippriority\n"
              + "ORDER BY revenue DESC, o.o_orderdate\n"
              + "FETCH FIRST 10 ROWS ONLY",

          // Q3: Regional supplier revenue (6-way join + date range)
          "SELECT n.n_name,\n"
              + "  SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue\n"
              + "FROM customer c\n"
              + "INNER JOIN orders o ON c.c_custkey = o.o_custkey\n"
              + "INNER JOIN lineitem l ON l.l_orderkey = o.o_orderkey\n"
              + "INNER JOIN supplier s\n"
              + "  ON l.l_suppkey = s.s_suppkey AND c.c_nationkey = s.s_nationkey\n"
              + "INNER JOIN nation n ON s.s_nationkey = n.n_nationkey\n"
              + "INNER JOIN region r ON n.n_regionkey = r.r_regionkey\n"
              + "WHERE r.r_name = 'ASIA'\n"
              + "  AND o.o_orderdate >= DATE '1994-01-01'\n"
              + "  AND o.o_orderdate < DATE '1995-01-01'\n"
              + "GROUP BY n.n_name\n"
              + "ORDER BY revenue DESC",

          // Q4: CTE + window functions (ROW_NUMBER, RANK, rolling SUM)
          "WITH customer_orders AS (\n"
              + "  SELECT o.o_custkey, o.o_orderkey, o.o_orderdate, o.o_totalprice,\n"
              + "    c.c_mktsegment\n"
              + "  FROM orders o\n"
              + "  INNER JOIN customer c ON o.o_custkey = c.c_custkey\n"
              + "  WHERE o.o_orderstatus = 'F'\n"
              + ")\n"
              + "SELECT o_custkey, o_orderkey, c_mktsegment, o_totalprice,\n"
              + "  ROW_NUMBER() OVER (\n"
              + "    PARTITION BY c_mktsegment ORDER BY o_totalprice DESC\n"
              + "  ) AS seg_row_num,\n"
              + "  RANK() OVER (\n"
              + "    PARTITION BY c_mktsegment ORDER BY o_totalprice DESC\n"
              + "  ) AS seg_rank,\n"
              + "  SUM(o_totalprice) OVER (\n"
              + "    PARTITION BY o_custkey\n"
              + "    ORDER BY o_orderdate\n"
              + "    ROWS BETWEEN 2 PRECEDING AND CURRENT ROW\n"
              + "  ) AS rolling_total\n"
              + "FROM customer_orders\n"
              + "ORDER BY c_mktsegment, seg_row_num",

          // Q5: Multi-dimensional aggregation with ROLLUP
          "SELECT c.c_mktsegment, o.o_orderpriority,\n"
              + "  SUM(o.o_totalprice) AS total_revenue,\n"
              + "  COUNT(*) AS order_cnt\n"
              + "FROM customer c\n"
              + "INNER JOIN orders o ON c.c_custkey = o.o_custkey\n"
              + "WHERE o.o_orderdate >= DATE '1995-01-01'\n"
              + "GROUP BY ROLLUP(c.c_mktsegment, o.o_orderpriority)\n"
              + "ORDER BY c.c_mktsegment, o.o_orderpriority",

          // Q6: Correlated EXISTS and NOT EXISTS subqueries
          "SELECT o.o_orderpriority, COUNT(*) AS order_count\n"
              + "FROM orders o\n"
              + "WHERE o.o_orderdate >= DATE '1993-07-01'\n"
              + "  AND o.o_orderdate < DATE '1993-10-01'\n"
              + "  AND EXISTS (\n"
              + "    SELECT 1 FROM lineitem l\n"
              + "    WHERE l.l_orderkey = o.o_orderkey\n"
              + "      AND l.l_commitdate < l.l_receiptdate\n"
              + "  )\n"
              + "  AND NOT EXISTS (\n"
              + "    SELECT 1 FROM lineitem l2\n"
              + "    WHERE l2.l_orderkey = o.o_orderkey\n"
              + "      AND l2.l_returnflag = 'R'\n"
              + "  )\n"
              + "GROUP BY o.o_orderpriority\n"
              + "ORDER BY o.o_orderpriority",

          // Q7: IN subquery + scalar subquery + HAVING
          "SELECT c.c_name, c.c_custkey, o.o_orderkey, o.o_orderdate, o.o_totalprice,\n"
              + "  SUM(l.l_quantity) AS total_qty\n"
              + "FROM customer c\n"
              + "INNER JOIN orders o ON c.c_custkey = o.o_custkey\n"
              + "INNER JOIN lineitem l ON o.o_orderkey = l.l_orderkey\n"
              + "WHERE o.o_orderkey IN (\n"
              + "  SELECT l2.l_orderkey\n"
              + "  FROM lineitem l2\n"
              + "  GROUP BY l2.l_orderkey\n"
              + "  HAVING SUM(l2.l_quantity) > 300\n"
              + ")\n"
              + "  AND c.c_acctbal > (SELECT AVG(c2.c_acctbal) FROM customer c2)\n"
              + "GROUP BY c.c_name, c.c_custkey, o.o_orderkey, o.o_orderdate, o.o_totalprice\n"
              + "ORDER BY o.o_totalprice DESC, o.o_orderdate\n"
              + "FETCH FIRST 20 ROWS ONLY",

          // Q8: CASE bucketing + string predicates + COUNT(DISTINCT ...)
          "SELECT p.p_brand,\n"
              + "  CASE\n"
              + "    WHEN p.p_size < 10 THEN 'SMALL'\n"
              + "    WHEN p.p_size < 25 THEN 'MEDIUM'\n"
              + "    WHEN p.p_size < 40 THEN 'LARGE'\n"
              + "    ELSE 'XLARGE'\n"
              + "  END AS size_bucket,\n"
              + "  COUNT(DISTINCT l.l_suppkey) AS supplier_cnt,\n"
              + "  SUM(CASE WHEN l.l_shipmode IN ('AIR', 'MAIL')\n"
              + "    THEN l.l_extendedprice ELSE 0 END) AS fast_rev,\n"
              + "  SUM(l.l_extendedprice) AS total_rev\n"
              + "FROM part p\n"
              + "INNER JOIN lineitem l ON p.p_partkey = l.l_partkey\n"
              + "WHERE p.p_type LIKE '%BRASS%'\n"
              + "  AND UPPER(SUBSTRING(p.p_name, 1, 5)) <> 'PROMO'\n"
              + "GROUP BY p.p_brand,\n"
              + "  CASE\n"
              + "    WHEN p.p_size < 10 THEN 'SMALL'\n"
              + "    WHEN p.p_size < 25 THEN 'MEDIUM'\n"
              + "    WHEN p.p_size < 40 THEN 'LARGE'\n"
              + "    ELSE 'XLARGE'\n"
              + "  END\n"
              + "HAVING SUM(l.l_extendedprice) > 10000\n"
              + "ORDER BY total_rev DESC",

          // Q9: Chained CTEs + LEFT JOIN + COALESCE
          "WITH nation_sales AS (\n"
              + "  SELECT s.s_nationkey AS nationkey,\n"
              + "    SUM(l.l_extendedprice * (1 - l.l_discount)) AS sales_rev\n"
              + "  FROM supplier s\n"
              + "  INNER JOIN lineitem l ON s.s_suppkey = l.l_suppkey\n"
              + "  WHERE l.l_shipdate >= DATE '1996-01-01'\n"
              + "  GROUP BY s.s_nationkey\n"
              + "),\n"
              + "nation_customers AS (\n"
              + "  SELECT c.c_nationkey AS nationkey,\n"
              + "    COUNT(*) AS cust_cnt,\n"
              + "    AVG(c.c_acctbal) AS avg_bal\n"
              + "  FROM customer c\n"
              + "  WHERE c.c_acctbal > 0\n"
              + "  GROUP BY c.c_nationkey\n"
              + ")\n"
              + "SELECT n.n_name, r.r_name,\n"
              + "  COALESCE(ns.sales_rev, 0) AS sales_rev,\n"
              + "  COALESCE(nc.cust_cnt, 0) AS cust_cnt,\n"
              + "  COALESCE(nc.avg_bal, 0) AS avg_bal\n"
              + "FROM nation n\n"
              + "INNER JOIN region r ON n.n_regionkey = r.r_regionkey\n"
              + "LEFT JOIN nation_sales ns ON n.n_nationkey = ns.nationkey\n"
              + "LEFT JOIN nation_customers nc ON n.n_nationkey = nc.nationkey\n"
              + "ORDER BY sales_rev DESC, n.n_name",

          // Q10: UNION ALL + outer GROUP BY + HAVING + ORDER BY + FETCH FIRST
          "SELECT entity_type, nation_name,\n"
              + "  COUNT(*) AS entity_cnt,\n"
              + "  SUM(balance) AS total_balance\n"
              + "FROM (\n"
              + "  SELECT 'CUSTOMER' AS entity_type, n.n_name AS nation_name,\n"
              + "    c.c_acctbal AS balance\n"
              + "  FROM customer c\n"
              + "  INNER JOIN nation n ON c.c_nationkey = n.n_nationkey\n"
              + "  WHERE c.c_acctbal > 0\n"
              + "  UNION ALL\n"
              + "  SELECT 'SUPPLIER' AS entity_type, n.n_name AS nation_name,\n"
              + "    s.s_acctbal AS balance\n"
              + "  FROM supplier s\n"
              + "  INNER JOIN nation n ON s.s_nationkey = n.n_nationkey\n"
              + "  WHERE s.s_acctbal > 0\n"
              + ") combined\n"
              + "GROUP BY entity_type, nation_name\n"
              + "HAVING SUM(balance) > 50000\n"
              + "ORDER BY total_balance DESC\n"
              + "FETCH FIRST 15 ROWS ONLY");

  private static final RelOptTable.ViewExpander NOOP_EXPANDER =
      (rowType, queryString, schemaPath, viewPath) -> {
        throw new UnsupportedOperationException("View expansion is not expected");
      };

  /**
   * State for {@link #parseCorpus(ParseState, Blackhole)}.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class ParseState {
    @Param({"core", "babel"})
    String sqlParserVariant;

    SqlParser.Config parserConfig;

    /** Initializes the configured parser grammar once per trial. */
    @Setup(Level.Trial)
    public void setup() {
      switch (sqlParserVariant) {
      case "core":
        parserConfig = SqlParser.config();
        break;
      case "babel":
        parserConfig = SqlParser.config().withParserFactory(SqlBabelParserImpl.FACTORY);
        break;
      default:
        throw new IllegalArgumentException("Unsupported sqlParserVariant: " + sqlParserVariant);
      }
    }
  }

  /**
   * State for {@link #validateCorpus(ValidateState, Blackhole)}.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup
  public static class ValidateState {
    JavaTypeFactory typeFactory;
    CalciteCatalogReader catalogReader;
    SqlOperatorTable operatorTable;
    SqlValidator.Config validatorConfig;
    SqlNode[] parsedNodes;

    /** Builds the analytical schema and pre-computes parsed ASTs once per trial. */
    @Setup(Level.Trial)
    public void setup() throws SqlParseException {
      typeFactory = new JavaTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
      catalogReader = createCatalogReader(typeFactory);
      operatorTable = SqlStdOperatorTable.instance();
      validatorConfig = SqlValidator.Config.DEFAULT;

      final SqlParser.Config parserConfig = SqlParser.config();
      final int n = CORPUS.size();
      parsedNodes = new SqlNode[n];
      for (int i = 0; i < n; i++) {
        parsedNodes[i] = SqlParser.create(CORPUS.get(i), parserConfig).parseQuery();
      }
    }
  }

  /**
   * State for {@link #sqlToRelCorpus(SqlToRelState, Blackhole)}.
   *
   * <p>Re-creates validators and validated {@link SqlNode}s in
   * {@link Setup @Setup(Level.Invocation)} because {@link SqlToRelConverter}
   * populates {@code SqlValidatorImpl.nodeToTypeMap} on each conversion, which
   * would otherwise accumulate entries across invocations. Note that JMH
   * {@code -prof gc} includes {@code Level.Invocation} setup allocations in
   * {@code gc.alloc.rate.norm}.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup
  public static class SqlToRelState {
    JavaTypeFactory typeFactory;
    CalciteCatalogReader catalogReader;
    SqlOperatorTable operatorTable;
    SqlValidator.Config validatorConfig;
    SqlToRelConverter.Config sqlToRelConfig;
    SqlNode[] parsedNodes;
    SqlNode[] validatedNodes;
    SqlValidator[] validators;

    /** Builds the analytical schema and pre-computes parsed ASTs once per trial. */
    @Setup(Level.Trial)
    public void setupTrial() throws SqlParseException {
      typeFactory = new JavaTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
      catalogReader = createCatalogReader(typeFactory);
      operatorTable = SqlStdOperatorTable.instance();
      validatorConfig = SqlValidator.Config.DEFAULT;
      sqlToRelConfig = SqlToRelConverter.config();

      final SqlParser.Config parserConfig = SqlParser.config();
      final int n = CORPUS.size();
      parsedNodes = new SqlNode[n];
      validatedNodes = new SqlNode[n];
      validators = new SqlValidator[n];
      for (int i = 0; i < n; i++) {
        parsedNodes[i] = SqlParser.create(CORPUS.get(i), parserConfig).parseQuery();
      }
    }

    /** Creates fresh validators and validated ASTs before each conversion invocation. */
    @Setup(Level.Invocation)
    public void setupInvocation() {
      for (int i = 0; i < parsedNodes.length; i++) {
        SqlValidator validator =
            SqlValidatorUtil.newValidator(operatorTable, catalogReader, typeFactory,
                validatorConfig);
        validatedNodes[i] = validator.validate(deepCopy(parsedNodes[i]));
        validators[i] = validator;
      }
    }
  }

  /**
   * State for {@link #relToSqlCorpus(UnparseState, Blackhole)}.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class UnparseState {
    @Param({"POSTGRESQL", "MYSQL", "ORACLE"})
    String dialect;

    SqlDialect sqlDialect;
    RelNode[] relNodes;

    /** Pre-builds {@link RelNode} plans for the corpus once per trial. */
    @Setup(Level.Trial)
    public void setup() throws SqlParseException {
      sqlDialect = SqlDialect.DatabaseProduct.valueOf(dialect).getDialect();
      final JavaTypeFactory typeFactory = new JavaTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
      final CalciteCatalogReader catalogReader = createCatalogReader(typeFactory);
      final SqlOperatorTable operatorTable = SqlStdOperatorTable.instance();
      final SqlParser.Config parserConfig = SqlParser.config();
      final SqlValidator.Config validatorConfig = SqlValidator.Config.DEFAULT;
      final SqlToRelConverter.Config sqlToRelConfig = SqlToRelConverter.config();

      final int n = CORPUS.size();
      relNodes = new RelNode[n];
      for (int i = 0; i < n; i++) {
        SqlNode parsed = SqlParser.create(CORPUS.get(i), parserConfig).parseQuery();
        SqlValidator validator =
            SqlValidatorUtil.newValidator(operatorTable, catalogReader, typeFactory,
                validatorConfig);
        SqlNode validated = validator.validate(parsed);
        RelOptCluster cluster = createCluster(typeFactory);
        SqlToRelConverter converter =
            new SqlToRelConverter(NOOP_EXPANDER, validator, catalogReader, cluster,
                StandardConvertletTable.INSTANCE, sqlToRelConfig);
        RelRoot root = converter.convertQuery(validated, false, true);
        relNodes[i] = root.rel;
      }
    }
  }

  /** Benchmarks parsing all queries in the corpus with {@link SqlParser}. */
  @Benchmark
  public void parseCorpus(ParseState state, Blackhole bh) throws SqlParseException {
    for (int i = 0, n = CORPUS.size(); i < n; i++) {
      SqlNode node = SqlParser.create(CORPUS.get(i), state.parserConfig).parseQuery();
      bh.consume(node);
    }
  }

  /**
   * Benchmarks validating all parsed {@link SqlNode}s in the corpus using a fresh
   * {@link SqlValidator} and deep-copied ASTs so no cached validation state is reused.
   */
  @Benchmark
  public void validateCorpus(ValidateState state, Blackhole bh) {
    final SqlNode[] parsedNodes = state.parsedNodes;
    for (int i = 0; i < parsedNodes.length; i++) {
      SqlValidator validator =
          SqlValidatorUtil.newValidator(state.operatorTable, state.catalogReader,
              state.typeFactory, state.validatorConfig);
      SqlNode validated = validator.validate(deepCopy(parsedNodes[i]));
      bh.consume(validated);
    }
  }

  /**
   * Benchmarks converting pre-validated {@link SqlNode}s to {@link RelNode}s.
   *
   * <p>Uses {@link SqlToRelState} with {@code @Setup(Level.Invocation)} fresh
   * validators so {@code SqlValidatorImpl.nodeToTypeMap} does not retain entries
   * across invocations; note that {@code Level.Invocation} setup allocations are
   * included in JMH {@code -prof gc}'s {@code gc.alloc.rate.norm} metric.
   */
  @Benchmark
  public void sqlToRelCorpus(SqlToRelState state, Blackhole bh) {
    final SqlNode[] validatedNodes = state.validatedNodes;
    final SqlValidator[] validators = state.validators;
    for (int i = 0; i < validatedNodes.length; i++) {
      RelOptCluster cluster = createCluster(state.typeFactory);
      SqlToRelConverter converter =
          new SqlToRelConverter(NOOP_EXPANDER, validators[i], state.catalogReader, cluster,
              StandardConvertletTable.INSTANCE, state.sqlToRelConfig);
      RelRoot root = converter.convertQuery(validatedNodes[i], false, true);
      bh.consume(root.rel);
    }
  }

  /** Benchmarks unparsing pre-built {@link RelNode}s back to dialect SQL strings. */
  @Benchmark
  public void relToSqlCorpus(UnparseState state, Blackhole bh) {
    final SqlDialect dialect = state.sqlDialect;
    final RelNode[] relNodes = state.relNodes;
    for (int i = 0; i < relNodes.length; i++) {
      RelToSqlConverter converter = new RelToSqlConverter(dialect);
      SqlNode sqlNode = converter.visitRoot(relNodes[i]).asStatement();
      bh.consume(sqlNode.toSqlString(dialect).getSql());
    }
  }

  private static RelOptCluster createCluster(JavaTypeFactory typeFactory) {
    VolcanoPlanner planner = new VolcanoPlanner();
    planner.addRelTraitDef(ConventionTraitDef.INSTANCE);
    planner.addRelTraitDef(RelCollationTraitDef.INSTANCE);
    return RelOptCluster.create(planner, new RexBuilder(typeFactory));
  }

  private static CalciteCatalogReader createCatalogReader(JavaTypeFactory typeFactory) {
    SchemaPlus rootSchema = Frameworks.createRootSchema(true);
    SchemaPlus tpchSchema = rootSchema.add("TPCH", new AbstractSchema());
    tpchSchema.add(
        "REGION", new FixedTable(b -> b
        .add("R_REGIONKEY", SqlTypeName.INTEGER)
        .add("R_NAME", SqlTypeName.VARCHAR, 25)
        .add("R_COMMENT", SqlTypeName.VARCHAR, 152)));
    tpchSchema.add(
        "NATION", new FixedTable(b -> b
        .add("N_NATIONKEY", SqlTypeName.INTEGER)
        .add("N_NAME", SqlTypeName.VARCHAR, 25)
        .add("N_REGIONKEY", SqlTypeName.INTEGER)
        .add("N_COMMENT", SqlTypeName.VARCHAR, 152)));
    tpchSchema.add(
        "SUPPLIER", new FixedTable(b -> b
        .add("S_SUPPKEY", SqlTypeName.INTEGER)
        .add("S_NAME", SqlTypeName.VARCHAR, 25)
        .add("S_NATIONKEY", SqlTypeName.INTEGER)
        .add("S_ACCTBAL", SqlTypeName.DECIMAL, 12, 2)
        .add("S_COMMENT", SqlTypeName.VARCHAR, 101)));
    tpchSchema.add(
        "CUSTOMER", new FixedTable(b -> b
        .add("C_CUSTKEY", SqlTypeName.INTEGER)
        .add("C_NAME", SqlTypeName.VARCHAR, 25)
        .add("C_NATIONKEY", SqlTypeName.INTEGER)
        .add("C_MKTSEGMENT", SqlTypeName.VARCHAR, 10)
        .add("C_ACCTBAL", SqlTypeName.DECIMAL, 12, 2)));
    tpchSchema.add(
        "PART", new FixedTable(b -> b
        .add("P_PARTKEY", SqlTypeName.INTEGER)
        .add("P_NAME", SqlTypeName.VARCHAR, 55)
        .add("P_BRAND", SqlTypeName.VARCHAR, 10)
        .add("P_TYPE", SqlTypeName.VARCHAR, 25)
        .add("P_SIZE", SqlTypeName.INTEGER)
        .add("P_RETAILPRICE", SqlTypeName.DECIMAL, 12, 2)));
    tpchSchema.add(
        "ORDERS", new FixedTable(b -> b
        .add("O_ORDERKEY", SqlTypeName.INTEGER)
        .add("O_CUSTKEY", SqlTypeName.INTEGER)
        .add("O_ORDERSTATUS", SqlTypeName.VARCHAR, 1)
        .add("O_TOTALPRICE", SqlTypeName.DECIMAL, 12, 2)
        .add("O_ORDERDATE", SqlTypeName.DATE)
        .add("O_ORDERPRIORITY", SqlTypeName.VARCHAR, 15)
        .add("O_SHIPPRIORITY", SqlTypeName.INTEGER)));
    tpchSchema.add(
        "LINEITEM", new FixedTable(b -> b
        .add("L_ORDERKEY", SqlTypeName.INTEGER)
        .add("L_PARTKEY", SqlTypeName.INTEGER)
        .add("L_SUPPKEY", SqlTypeName.INTEGER)
        .add("L_LINENUMBER", SqlTypeName.INTEGER)
        .add("L_QUANTITY", SqlTypeName.DECIMAL, 12, 2)
        .add("L_EXTENDEDPRICE", SqlTypeName.DECIMAL, 12, 2)
        .add("L_DISCOUNT", SqlTypeName.DECIMAL, 12, 2)
        .add("L_TAX", SqlTypeName.DECIMAL, 12, 2)
        .add("L_RETURNFLAG", SqlTypeName.VARCHAR, 1)
        .add("L_LINESTATUS", SqlTypeName.VARCHAR, 1)
        .add("L_SHIPDATE", SqlTypeName.DATE)
        .add("L_COMMITDATE", SqlTypeName.DATE)
        .add("L_RECEIPTDATE", SqlTypeName.DATE)
        .add("L_SHIPMODE", SqlTypeName.VARCHAR, 10)));

    return new CalciteCatalogReader(
        CalciteSchema.from(rootSchema),
        ImmutableList.of("TPCH"),
        typeFactory,
        CalciteConnectionConfig.DEFAULT);
  }

  private static SqlNode deepCopy(SqlNode node) {
    return requireNonNull(node.accept(SqlDeepCopyShuttle.INSTANCE), "cloned node");
  }

  /**
   * Deep-copies a {@link SqlNode} tree so repeated validation runs operate on an
   * unmutated AST.
   */
  private static final class SqlDeepCopyShuttle extends SqlShuttle {
    static final SqlDeepCopyShuttle INSTANCE = new SqlDeepCopyShuttle();

    @Override public @Nullable SqlNode visit(SqlLiteral literal) {
      return SqlNode.clone(literal);
    }

    @Override public @Nullable SqlNode visit(SqlIdentifier id) {
      return SqlNode.clone(id);
    }

    @Override public @Nullable SqlNode visit(SqlDataTypeSpec type) {
      return SqlNode.clone(type);
    }

    @Override public @Nullable SqlNode visit(SqlDynamicParam param) {
      return SqlNode.clone(param);
    }

    @Override public @Nullable SqlNode visit(SqlIntervalQualifier intervalQualifier) {
      return SqlNode.clone(intervalQualifier);
    }

    @Override public @Nullable SqlNode visit(SqlCall call) {
      CallCopyingArgHandler argHandler = new CallCopyingArgHandler(call, true);
      call.getOperator().acceptCall(this, call, false, argHandler);
      return argHandler.result();
    }

    @Override public @Nullable SqlNode visit(SqlNodeList nodeList) {
      List<@Nullable SqlNode> copy = new ArrayList<>(nodeList.size());
      for (SqlNode operand : nodeList) {
        copy.add(operand == null ? null : operand.accept(this));
      }
      return SqlNodeList.of(nodeList.getParserPosition(), copy);
    }
  }

  /**
   * Minimal metadata-only table definition for front-end/back-end SQL pipeline
   * benchmarking.
   */
  private static final class FixedTable extends AbstractTable {
    private final RowTypePopulator populator;

    FixedTable(RowTypePopulator populator) {
      this.populator = populator;
    }

    @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
      RelDataTypeFactory.Builder builder = typeFactory.builder();
      populator.populate(builder);
      return builder.build();
    }
  }

  /** Callback to populate columns on a {@link RelDataTypeFactory.Builder}. */
  @FunctionalInterface
  private interface RowTypePopulator {
    void populate(RelDataTypeFactory.Builder builder);
  }

  /** Runs this benchmark standalone with GC profiling. */
  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(SqlPipelineCorpusBenchmark.class.getSimpleName())
        .addProfiler(GCProfiler.class)
        .detectJvmArgs()
        .build();
    new Runner(opt).run();
  }
}
