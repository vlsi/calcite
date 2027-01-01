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

import org.apache.calcite.DataContext;
import org.apache.calcite.adapter.enumerable.EnumerableConvention;
import org.apache.calcite.adapter.enumerable.EnumerableInterpretable;
import org.apache.calcite.adapter.enumerable.EnumerableRel;
import org.apache.calcite.adapter.enumerable.EnumerableRules;
import org.apache.calcite.adapter.java.AbstractQueryableTable;
import org.apache.calcite.adapter.java.JavaTypeFactory;
import org.apache.calcite.avatica.util.DateTimeUtils;
import org.apache.calcite.avatica.util.TimeUnitRange;
import org.apache.calcite.config.CalciteConnectionConfig;
import org.apache.calcite.config.CalciteConnectionProperty;
import org.apache.calcite.config.Lex;
import org.apache.calcite.jdbc.CalcitePrepare;
import org.apache.calcite.jdbc.CalciteSchema;
import org.apache.calcite.jdbc.JavaTypeFactoryImpl;
import org.apache.calcite.linq4j.Enumerable;
import org.apache.calcite.linq4j.Enumerator;
import org.apache.calcite.linq4j.Linq4j;
import org.apache.calcite.linq4j.QueryProvider;
import org.apache.calcite.linq4j.QueryProviderImpl;
import org.apache.calcite.linq4j.Queryable;
import org.apache.calcite.plan.ConventionTraitDef;
import org.apache.calcite.plan.RelOptCluster;
import org.apache.calcite.plan.RelOptRule;
import org.apache.calcite.plan.RelOptTable;
import org.apache.calcite.plan.RelOptUtil;
import org.apache.calcite.plan.RelTraitSet;
import org.apache.calcite.plan.volcano.AbstractConverter;
import org.apache.calcite.plan.volcano.VolcanoPlanner;
import org.apache.calcite.prepare.CalciteCatalogReader;
import org.apache.calcite.rel.RelCollation;
import org.apache.calcite.rel.RelCollationTraitDef;
import org.apache.calcite.rel.RelCollations;
import org.apache.calcite.rel.RelFieldCollation;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.RelRoot;
import org.apache.calcite.rel.rules.CoreRules;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rel.type.RelDataTypeSystem;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.runtime.Bindable;
import org.apache.calcite.runtime.SqlFunctions;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.Statistic;
import org.apache.calcite.schema.Statistics;
import org.apache.calcite.schema.impl.AbstractSchema;
import org.apache.calcite.sql.SqlNode;
import org.apache.calcite.sql.fun.SqlStdOperatorTable;
import org.apache.calcite.sql.parser.SqlParseException;
import org.apache.calcite.sql.parser.SqlParser;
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

import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.Locale;
import java.util.Random;
import java.util.concurrent.TimeUnit;

import static java.util.Objects.requireNonNull;

/**
 * Benchmarks in-memory {@code Enumerable} physical operator execution and direct
 * {@link SqlFunctions} runtime hot paths without JDBC/HSQLDB I/O or Janino
 * compilation inside the measured loop.
 *
 * <p>All physical plans are optimized and compiled to {@link Bindable} once in
 * {@link Setup @Setup(Level.Trial)}, and verified to contain their intended
 * {@code Enumerable} physical operator:
 * <ul>
 *   <li>{@link #hashJoin}: {@code EnumerableHashJoin}</li>
 *   <li>{@link #mergeJoin}: {@code EnumerableMergeJoin} over inputs pre-sorted
 *       by join key with declared collation (verified free of
 *       {@code EnumerableSort})</li>
 *   <li>{@link #hashAggregate}: {@code EnumerableAggregate}</li>
 *   <li>{@link #windowFunction}: {@code EnumerableWindow}</li>
 *   <li>{@link #filterAndCalc}: {@code EnumerableCalc}</li>
 *   <li>{@link #sqlFunctionsMicro}: direct {@link SqlFunctions} and
 *       {@link DateTimeUtils} calls isolated from Enumerable overhead.</li>
 * </ul>
 */
@Fork(1)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MILLISECONDS)
@Threads(1)
public class EnumerableExecutionBenchmark {

  private static final String JOIN_SQL =
      "SELECT o.orderId, o.amount, c.segment\n"
          + "FROM bench.orders o\n"
          + "INNER JOIN bench.customers c ON o.custId = c.custId";

  private static final String HASH_AGGREGATE_SQL =
      "SELECT o.categoryId, o.status,\n"
          + "  COUNT(*) AS cnt,\n"
          + "  SUM(o.amount) AS total_amount,\n"
          + "  AVG(o.amount) AS avg_amount\n"
          + "FROM bench.orders o\n"
          + "GROUP BY o.categoryId, o.status";

  private static final String WINDOW_FUNCTION_SQL =
      "SELECT o.orderId, o.categoryId, o.amount,\n"
          + "  SUM(o.amount) OVER (\n"
          + "    PARTITION BY o.categoryId\n"
          + "    ORDER BY o.orderId\n"
          + "    ROWS BETWEEN 5 PRECEDING AND CURRENT ROW\n"
          + "  ) AS rolling_sum,\n"
          + "  ROW_NUMBER() OVER (\n"
          + "    PARTITION BY o.categoryId\n"
          + "    ORDER BY o.orderId\n"
          + "  ) AS rn\n"
          + "FROM bench.orders o";

  private static final String FILTER_AND_CALC_SQL =
      "SELECT o.orderId,\n"
          + "  CASE\n"
          + "    WHEN o.amount > 75.0 THEN o.amount * (1.0 - o.discount) * 1.1\n"
          + "    WHEN o.amount > 40.0 THEN o.amount * (1.0 - o.discount)\n"
          + "    ELSE o.amount\n"
          + "  END AS net_amount,\n"
          + "  UPPER(SUBSTRING(o.comment, 1, 12)) AS code_prefix\n"
          + "FROM bench.orders o\n"
          + "WHERE o.comment LIKE '%express%'\n"
          + "  AND o.amount > 20.0";

  private static final RelOptTable.ViewExpander NOOP_EXPANDER =
      (rowType, queryString, schemaPath, viewPath) -> {
        throw new UnsupportedOperationException("View expansion is not expected");
      };

  /**
   * Trial state holding the deterministically populated in-memory schema (with
   * inputs pre-sorted by {@code custId} and declared collation for merge join)
   * and pre-compiled {@link Bindable} physical plans for each Enumerable
   * operator.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class ExecutionState {
    @Param({"1000", "20000"})
    int execRowCount;

    DataContext dataContext;
    Bindable<@Nullable Object[]> hashJoinBindable;
    Bindable<@Nullable Object[]> mergeJoinBindable;
    Bindable<@Nullable Object[]> hashAggregateBindable;
    Bindable<@Nullable Object[]> windowFunctionBindable;
    Bindable<@Nullable Object[]> filterAndCalcBindable;

    /** Populates the in-memory schema and compiles all physical plans once per trial. */
    @Setup(Level.Trial)
    public void setup() throws SqlParseException {
      JavaTypeFactory typeFactory = new JavaTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
      BenchSchema benchData = new BenchSchema(execRowCount);
      SchemaPlus rootSchema = Frameworks.createRootSchema(true);
      SchemaPlus benchSchema = rootSchema.add("bench", new AbstractSchema());
      benchSchema.add(
          "orders",
          new SortedPojoTable<>(Order.class, benchData.orders, typeFactory, "custId"));
      benchSchema.add(
          "customers",
          new SortedPojoTable<>(Customer.class, benchData.customers, typeFactory, "custId"));
      dataContext = new SimpleDataContext(rootSchema, typeFactory);

      CalciteConnectionConfig connConfig =
          CalciteConnectionConfig.DEFAULT.set(CalciteConnectionProperty.CASE_SENSITIVE, "true");
      CalciteCatalogReader catalogReader =
          new CalciteCatalogReader(
              CalciteSchema.from(rootSchema),
              ImmutableList.of("bench"),
              typeFactory,
              connConfig);

      hashJoinBindable =
          compilePlan(JOIN_SQL, typeFactory, catalogReader,
              ImmutableList.of(
                  CoreRules.FILTER_TO_CALC,
                  CoreRules.PROJECT_TO_CALC,
                  CoreRules.CALC_MERGE,
                  EnumerableRules.ENUMERABLE_TABLE_SCAN_RULE,
                  EnumerableRules.ENUMERABLE_CALC_RULE,
                  EnumerableRules.ENUMERABLE_JOIN_RULE),
              "EnumerableHashJoin", null, execRowCount, dataContext);

      mergeJoinBindable =
          compilePlan(JOIN_SQL, typeFactory, catalogReader,
              ImmutableList.of(
                  CoreRules.FILTER_TO_CALC,
                  CoreRules.PROJECT_TO_CALC,
                  CoreRules.CALC_MERGE,
                  EnumerableRules.ENUMERABLE_TABLE_SCAN_RULE,
                  EnumerableRules.ENUMERABLE_CALC_RULE,
                  EnumerableRules.ENUMERABLE_SORT_RULE,
                  EnumerableRules.ENUMERABLE_MERGE_JOIN_RULE),
              "EnumerableMergeJoin", "EnumerableSort", execRowCount, dataContext);

      hashAggregateBindable =
          compilePlan(HASH_AGGREGATE_SQL, typeFactory, catalogReader,
              ImmutableList.of(
                  CoreRules.AGGREGATE_REDUCE_FUNCTIONS,
                  CoreRules.FILTER_TO_CALC,
                  CoreRules.PROJECT_TO_CALC,
                  CoreRules.CALC_MERGE,
                  EnumerableRules.ENUMERABLE_TABLE_SCAN_RULE,
                  EnumerableRules.ENUMERABLE_CALC_RULE,
                  EnumerableRules.ENUMERABLE_AGGREGATE_RULE),
              "EnumerableAggregate", null, -1, dataContext);

      windowFunctionBindable =
          compilePlan(WINDOW_FUNCTION_SQL, typeFactory, catalogReader,
              ImmutableList.of(
                  CoreRules.PROJECT_TO_LOGICAL_PROJECT_AND_WINDOW,
                  CoreRules.FILTER_TO_CALC,
                  CoreRules.PROJECT_TO_CALC,
                  CoreRules.CALC_MERGE,
                  EnumerableRules.ENUMERABLE_TABLE_SCAN_RULE,
                  EnumerableRules.ENUMERABLE_CALC_RULE,
                  EnumerableRules.ENUMERABLE_SORT_RULE,
                  EnumerableRules.ENUMERABLE_WINDOW_RULE),
              "EnumerableWindow", null, execRowCount, dataContext);

      filterAndCalcBindable =
          compilePlan(FILTER_AND_CALC_SQL, typeFactory, catalogReader,
              ImmutableList.of(
                  CoreRules.FILTER_TO_CALC,
                  CoreRules.PROJECT_TO_CALC,
                  CoreRules.CALC_MERGE,
                  EnumerableRules.ENUMERABLE_TABLE_SCAN_RULE,
                  EnumerableRules.ENUMERABLE_CALC_RULE),
              "EnumerableCalc", null, -1, dataContext);
    }
  }

  /**
   * Trial state holding deterministic input arrays for direct {@link SqlFunctions}
   * microbenchmarking.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup
  public static class SqlFunctionsState {
    private static final int BATCH_SIZE = 256;

    String[] values;
    String[] paddedValues;
    long[] timestamps;
    SqlFunctions.LikeFunction likeFunction;
    SqlFunctions.SimilarFunction similarFunction;

    /** Populates deterministic strings and timestamps once per trial. */
    @Setup(Level.Trial)
    public void setup() {
      Random rnd = new Random(42L);
      values = new String[BATCH_SIZE];
      paddedValues = new String[BATCH_SIZE];
      timestamps = new long[BATCH_SIZE];
      final String[] prefixes = {"urgent", "priority", "standard", "economy"};
      final String[] modes = {"express", "ground", "air", "freight"};
      final long baseTs = 1704067200000L; // 2024-01-01T00:00:00Z
      for (int i = 0; i < BATCH_SIZE; i++) {
        String s = prefixes[rnd.nextInt(prefixes.length)]
            + "_" + modes[rnd.nextInt(modes.length)]
            + "_" + String.format(Locale.ROOT, "%04d", rnd.nextInt(10000));
        values[i] = s;
        paddedValues[i] = "   " + s + "   ";
        timestamps[i] = baseTs + (long) rnd.nextInt(365 * 24 * 60) * 60_000L;
      }
      likeFunction = new SqlFunctions.LikeFunction();
      similarFunction = new SqlFunctions.SimilarFunction();
    }
  }

  /** Benchmarks {@code EnumerableHashJoin} execution over orders and customers. */
  @Benchmark
  public long hashJoin(ExecutionState state, Blackhole bh) {
    return consumeAll(state.hashJoinBindable, state.dataContext, bh);
  }

  /**
   * Benchmarks {@code EnumerableMergeJoin} execution over pre-sorted orders and
   * customers without an {@code EnumerableSort} wrapper.
   */
  @Benchmark
  public long mergeJoin(ExecutionState state, Blackhole bh) {
    return consumeAll(state.mergeJoinBindable, state.dataContext, bh);
  }

  /** Benchmarks {@code EnumerableAggregate} execution with COUNT, SUM, and AVG. */
  @Benchmark
  public long hashAggregate(ExecutionState state, Blackhole bh) {
    return consumeAll(state.hashAggregateBindable, state.dataContext, bh);
  }

  /** Benchmarks {@code EnumerableWindow} execution with rolling SUM and ROW_NUMBER. */
  @Benchmark
  public long windowFunction(ExecutionState state, Blackhole bh) {
    return consumeAll(state.windowFunctionBindable, state.dataContext, bh);
  }

  /** Benchmarks {@code EnumerableCalc} with arithmetic, CASE, LIKE, UPPER, and SUBSTRING. */
  @Benchmark
  public long filterAndCalc(ExecutionState state, Blackhole bh) {
    return consumeAll(state.filterAndCalcBindable, state.dataContext, bh);
  }

  /**
   * Benchmarks direct {@link SqlFunctions} and {@link DateTimeUtils} runtime calls
   * ({@code like}, {@code similar}, {@code upper}, {@code trim}, timestamp
   * {@code floor}/{@code ceil}) isolated from Enumerable iterator overhead.
   *
   * <p>Note that {@link SqlFunctions.LikeFunction} and
   * {@link SqlFunctions.SimilarFunction} back their compiled regexes with static
   * caches, so calling them with constant patterns measures cache lookups plus
   * pattern matching rather than regex recompilation.
   */
  @Benchmark
  @OutputTimeUnit(TimeUnit.MICROSECONDS)
  public void sqlFunctionsMicro(SqlFunctionsState state, Blackhole bh) {
    final String[] values = state.values;
    final String[] paddedValues = state.paddedValues;
    final long[] timestamps = state.timestamps;
    final SqlFunctions.LikeFunction likeFn = state.likeFunction;
    final SqlFunctions.SimilarFunction similarFn = state.similarFunction;
    for (int i = 0; i < values.length; i++) {
      final String s = values[i];
      bh.consume(likeFn.like(s, "%express%"));
      bh.consume(similarFn.similar(s, "(urgent|priority)_[a-z]+_[0-9]+"));
      bh.consume(SqlFunctions.upper(s));
      bh.consume(SqlFunctions.trim(true, true, " ", paddedValues[i]));
      bh.consume(SqlFunctions.floor(timestamps[i], DateTimeUtils.MILLIS_PER_HOUR));
      bh.consume(DateTimeUtils.unixTimestampFloor(TimeUnitRange.MONTH, timestamps[i]));
      bh.consume(DateTimeUtils.unixTimestampCeil(TimeUnitRange.QUARTER, timestamps[i]));
    }
  }

  private static long consumeAll(Bindable<@Nullable Object[]> bindable,
      DataContext dataContext, Blackhole bh) {
    long count = 0L;
    try (Enumerator<@Nullable Object[]> enumerator = bindable.bind(dataContext).enumerator()) {
      while (enumerator.moveNext()) {
        bh.consume(enumerator.current());
        count++;
      }
    }
    return count;
  }

  @SuppressWarnings("unchecked")
  private static Bindable<@Nullable Object[]> compilePlan(
      String sql,
      JavaTypeFactory typeFactory,
      CalciteCatalogReader catalogReader,
      List<RelOptRule> rules,
      String expectedOperator,
      @Nullable String forbiddenOperator,
      long expectedRowCount,
      DataContext dataContext) throws SqlParseException {
    final SqlParser.Config parserConfig = SqlParser.config().withLex(Lex.JAVA);
    final SqlNode parsed = SqlParser.create(sql, parserConfig).parseQuery();
    final SqlValidator validator =
        SqlValidatorUtil.newValidator(SqlStdOperatorTable.instance(), catalogReader, typeFactory,
            SqlValidator.Config.DEFAULT);
    final SqlNode validated = validator.validate(parsed);

    final VolcanoPlanner planner = new VolcanoPlanner();
    planner.addRelTraitDef(ConventionTraitDef.INSTANCE);
    planner.addRelTraitDef(RelCollationTraitDef.INSTANCE);
    planner.addRule(AbstractConverter.ExpandConversionRule.INSTANCE);
    for (RelOptRule rule : rules) {
      planner.addRule(rule);
    }

    final RelOptCluster cluster = RelOptCluster.create(planner, new RexBuilder(typeFactory));
    final SqlToRelConverter converter =
        new SqlToRelConverter(NOOP_EXPANDER, validator, catalogReader, cluster,
            StandardConvertletTable.INSTANCE, SqlToRelConverter.config());
    final RelRoot root = converter.convertQuery(validated, false, true);
    final RelTraitSet desiredTraits =
        root.rel.getTraitSet().replace(EnumerableConvention.INSTANCE);
    final RelNode converted = planner.changeTraits(root.rel, desiredTraits);
    planner.setRoot(converted);

    final EnumerableRel physical = (EnumerableRel) planner.findBestExp();
    final String planText = RelOptUtil.toString(physical);
    if (!planText.contains(expectedOperator)) {
      throw new IllegalStateException(
          String.format(Locale.ROOT, "Expected physical operator %s in plan:%n%s",
              expectedOperator, planText));
    }
    if (forbiddenOperator != null && planText.contains(forbiddenOperator)) {
      throw new IllegalStateException(
          String.format(Locale.ROOT, "Unexpected physical operator %s in plan:%n%s",
              forbiddenOperator, planText));
    }

    final Bindable<@Nullable Object[]> bindable =
        (Bindable<@Nullable Object[]>) EnumerableInterpretable.toBindable(
            Collections.emptyMap(),
            CalcitePrepare.Dummy.getSparkHandler(false),
            physical,
            EnumerableRel.Prefer.ARRAY);

    // Sanity-check once during setup that execution yields expected results.
    long rows = 0L;
    try (Enumerator<@Nullable Object[]> enumerator = bindable.bind(dataContext).enumerator()) {
      while (enumerator.moveNext()) {
        rows++;
      }
    }
    if (rows == 0L) {
      throw new IllegalStateException("Benchmark plan produced 0 rows for " + expectedOperator);
    }
    if (expectedRowCount >= 0 && rows != expectedRowCount) {
      throw new IllegalStateException("Expected " + expectedRowCount + " rows for "
          + expectedOperator + " but got " + rows);
    }
    return bindable;
  }

  /**
   * In-memory {@link AbstractQueryableTable} backed by a pre-sorted POJO array
   * that exposes its sort order via {@link #getStatistic()}.
   *
   * @param <T> POJO element type
   */
  private static final class SortedPojoTable<T> extends AbstractQueryableTable {
    private final Class<T> elementClass;
    private final Enumerable<T> enumerable;
    private final Statistic statistic;

    SortedPojoTable(Class<T> elementClass, T[] rows, JavaTypeFactory typeFactory,
        String sortField) {
      super(elementClass);
      this.elementClass = elementClass;
      this.enumerable = Linq4j.asEnumerable(rows);
      RelDataType rowType = typeFactory.createStructType(elementClass);
      int sortColIndex =
          requireNonNull(rowType.getField(sortField, true, false), sortField).getIndex();
      RelCollation collation =
          RelCollations.of(
              new RelFieldCollation(sortColIndex, RelFieldCollation.Direction.ASCENDING,
                  RelFieldCollation.NullDirection.LAST));
      this.statistic =
          Statistics.of(rows.length, ImmutableList.of(), ImmutableList.of(collation));
    }

    @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
      return ((JavaTypeFactory) typeFactory).createStructType(elementClass);
    }

    @Override public Statistic getStatistic() {
      return statistic;
    }

    @SuppressWarnings("unchecked")
    @Override public <E> Queryable<E> asQueryable(QueryProvider queryProvider,
        SchemaPlus schema, String tableName) {
      return (Queryable<E>) enumerable.asQueryable();
    }
  }

  /** Lightweight {@link DataContext} exposing the in-memory root schema. */
  private static final class SimpleDataContext implements DataContext {
    private static final QueryProvider NOOP_QUERY_PROVIDER = new QueryProviderImpl() {
      @Override public <T> Enumerator<T> executeQuery(Queryable<T> queryable) {
        throw new UnsupportedOperationException();
      }
    };

    private final SchemaPlus rootSchema;
    private final JavaTypeFactory typeFactory;

    SimpleDataContext(SchemaPlus rootSchema, JavaTypeFactory typeFactory) {
      this.rootSchema = rootSchema;
      this.typeFactory = typeFactory;
    }

    @Override public SchemaPlus getRootSchema() {
      return rootSchema;
    }

    @Override public JavaTypeFactory getTypeFactory() {
      return typeFactory;
    }

    @Override public QueryProvider getQueryProvider() {
      return NOOP_QUERY_PROVIDER;
    }

    @Override public @Nullable Object get(String name) {
      return null;
    }
  }

  /**
   * Deterministically populated in-memory data holder with rows sorted by
   * {@code custId}.
   */
  public static class BenchSchema {
    public final Order[] orders;
    public final Customer[] customers;

    /** Creates {@code rowCount} orders and {@code max(1, rowCount / 10)} customers. */
    public BenchSchema(int rowCount) {
      final int customerCount = Math.max(1, rowCount / 10);
      final Random rnd = new Random(42L);
      final String[] segments = {"BUILDING", "AUTOMOBILE", "MACHINERY", "HOUSEHOLD", "FURNITURE"};
      final String[] statuses = {"OPEN", "CLOSED", "PENDING", "CANCELLED"};
      final String[] prefixes = {"urgent", "priority", "standard", "economy"};
      final String[] modes = {"express", "ground", "air", "freight"};

      this.customers = new Customer[customerCount];
      for (int i = 0; i < customerCount; i++) {
        this.customers[i] =
            new Customer(
                i,
                "customer_" + i,
                segments[rnd.nextInt(segments.length)],
                rnd.nextInt(25));
      }

      this.orders = new Order[rowCount];
      for (int i = 0; i < rowCount; i++) {
        String comment = prefixes[rnd.nextInt(prefixes.length)]
            + "_" + modes[rnd.nextInt(modes.length)]
            + "_" + String.format(Locale.ROOT, "%04d", i % 10000);
        this.orders[i] =
            new Order(
                i,
                rnd.nextInt(customerCount),
                rnd.nextInt(20),
                19000 + rnd.nextInt(365),
                10.0 + rnd.nextInt(10000) / 100.0,
                rnd.nextInt(20) / 100.0,
                statuses[rnd.nextInt(statuses.length)],
                comment);
      }
      Arrays.sort(this.orders,
          Comparator.comparingInt((Order o) -> o.custId)
              .thenComparingInt(o -> o.orderId));
      Arrays.sort(this.customers, Comparator.comparingInt(c -> c.custId));
    }
  }

  /** Order row record for {@link BenchSchema}. */
  public static class Order {
    public final int orderId;
    public final int custId;
    public final int categoryId;
    public final int orderDay;
    public final double amount;
    public final double discount;
    public final String status;
    public final String comment;

    /** Creates an order row. */
    public Order(int orderId, int custId, int categoryId, int orderDay,
        double amount, double discount, String status, String comment) {
      this.orderId = orderId;
      this.custId = custId;
      this.categoryId = categoryId;
      this.orderDay = orderDay;
      this.amount = amount;
      this.discount = discount;
      this.status = status;
      this.comment = comment;
    }
  }

  /** Customer row record for {@link BenchSchema}. */
  public static class Customer {
    public final int custId;
    public final String name;
    public final String segment;
    public final int nationId;

    /** Creates a customer row. */
    public Customer(int custId, String name, String segment, int nationId) {
      this.custId = custId;
      this.name = name;
      this.segment = segment;
      this.nationId = nationId;
    }
  }

  /** Runs this benchmark standalone with GC profiling. */
  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(EnumerableExecutionBenchmark.class.getSimpleName())
        .addProfiler(GCProfiler.class)
        .detectJvmArgs()
        .build();
    new Runner(opt).run();
  }
}
