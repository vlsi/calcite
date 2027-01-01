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
package org.apache.calcite.test;

import org.apache.calcite.jdbc.JavaTypeFactoryImpl;
import org.apache.calcite.plan.RelOptPredicateList;
import org.apache.calcite.plan.hep.HepMatchOrder;
import org.apache.calcite.plan.hep.HepPlanner;
import org.apache.calcite.plan.hep.HepProgram;
import org.apache.calcite.rel.RelNode;
import org.apache.calcite.rel.logical.LogicalUnion;
import org.apache.calcite.rel.rules.CoreRules;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rel.type.RelDataTypeField;
import org.apache.calcite.rel.type.RelDataTypeFieldImpl;
import org.apache.calcite.rel.type.RelDataTypeSystem;
import org.apache.calcite.rel.type.RelRecordType;
import org.apache.calcite.rel.type.StructKind;
import org.apache.calcite.rex.RexBuilder;
import org.apache.calcite.rex.RexCall;
import org.apache.calcite.rex.RexNode;
import org.apache.calcite.rex.RexSimplify;
import org.apache.calcite.rex.RexUtil;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.impl.AbstractTable;
import org.apache.calcite.sql.SqlNode;
import org.apache.calcite.sql.fun.SqlStdOperatorTable;
import org.apache.calcite.sql.parser.SqlParseException;
import org.apache.calcite.sql.parser.SqlParser;
import org.apache.calcite.sql.type.SqlTypeFactoryImpl;
import org.apache.calcite.sql.type.SqlTypeName;
import org.apache.calcite.sql.validate.SqlValidator;
import org.apache.calcite.sql.validate.SqlValidatorCatalogReader;
import org.apache.calcite.sql.validate.SqlValidatorUtil;
import org.apache.calcite.test.catalog.MockCatalogReaderSimple;
import org.apache.calcite.tools.Frameworks;
import org.apache.calcite.tools.RelBuilder;
import org.apache.calcite.util.Pair;

import com.google.common.collect.ImmutableList;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Test;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import java.lang.management.ManagementFactory;
import java.lang.management.ThreadMXBean;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.concurrent.atomic.AtomicLong;
import java.util.function.Consumer;
import java.util.function.Supplier;

import static org.hamcrest.CoreMatchers.is;
import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.greaterThan;
import static org.hamcrest.Matchers.hasSize;
import static org.hamcrest.Matchers.lessThan;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import static java.util.Objects.requireNonNull;

/**
 * Tier 0 deterministic {@code O(N^2)} scaling guardrails.
 *
 * <p>Uses per-thread allocated bytes ({@code com.sun.management.ThreadMXBean})
 * and deterministic structural counters (output {@link RexNode} counts,
 * {@link RelDataTypeField} name access counts, and {@link HepPlanner} rule
 * attempt counts) rather than wall-clock time to verify sub-quadratic scaling
 * between {@code N} and {@code 10 * N}.
 *
 * <p>For a 10x input growth, {@code O(N)} work scales by ~10x whereas
 * {@code O(N^2)} work scales by ~100x; asserting generous sub-quadratic
 * ceilings keeps these tests deterministic on shared CI runners while catching
 * accidental quadratic regressions.
 */
class PerfScalingGuardTest {
  private static final Logger LOGGER =
      LoggerFactory.getLogger(PerfScalingGuardTest.class);

  /**
   * Generous upper bound for a 10x input increase: O(N) is ~10x, O(N log N) is
   * ~13-15x, and O(N^2) is ~100x.
   */
  private static final double MAX_SUBQUADRATIC_ALLOC_RATIO = 35.0;

  /**
   * Tighter allocation bound for {@link HepPlanner} {@code largePlanMode=true}
   * on a {@code UNION} tree: linear mode scales at ~9.5-9.7x while disabling
   * {@code largePlanMode} scales at ~33.3x.
   */
  private static final double MAX_HEP_LARGE_PLAN_ALLOC_RATIO = 20.0;

  /**
   * Upper bound for {@code RexSimplify} boolean {@code CASE} allocations at
   * {@code N=20} vs {@code N=200}: {@code simplifyBooleanCaseGeneric} still
   * builds intermediate {@code andNot} terms across the {@code N/8} merged
   * branches before {@code simplify} collapses the output to a 3-node
   * {@code SEARCH}, yielding ~29-39x allocation growth across JDKs while
   * keeping the output strictly O(1) in node count. A CALCITE-8066 regression
   * pushes both output node count (~54x) and allocations well past 100x.
   */
  private static final double MAX_CASE_SIMPLIFY_ALLOC_RATIO = 60.0;

  /**
   * Tight linear bound for deterministic structural counters on a 10x input
   * increase (expected ~10x for O(N), ~100x for O(N^2)).
   */
  private static final double MAX_LINEAR_COUNT_RATIO = 15.0;

  private static final @Nullable ThreadAllocationTracker TRACKER =
      ThreadAllocationTracker.create();

  /**
   * Guards against quadratic operand-array copying during validation of large
   * string {@code ARRAY[...]} literals
   * (<a href="https://issues.apache.org/jira/browse/CALCITE-7782">[CALCITE-7782]</a>).
   */
  @Test void testLargeStringArrayValidationScaling() {
    final int smallN = 500;
    final int largeN = smallN * 10;

    final RelDataTypeFactory typeFactory =
        new SqlTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
    final SqlValidatorCatalogReader catalogReader =
        MockCatalogReaderSimple.create(typeFactory, true);

    final String smallSql = buildStringArraySql(smallN);
    final String largeSql = buildStringArraySql(largeN);

    final Supplier<SqlNode> smallSetup = () -> parseUnchecked(smallSql);
    final Supplier<SqlNode> largeSetup = () -> parseUnchecked(largeSql);
    final Consumer<SqlNode> validateAction = node -> {
      final SqlValidator validator =
          SqlValidatorUtil.newValidator(SqlStdOperatorTable.instance(),
              catalogReader, typeFactory, SqlValidator.Config.DEFAULT);
      validator.validate(node);
    };

    // Warm up classloading and caches before measuring allocations.
    validateAction.accept(smallSetup.get());

    final long smallBytes =
        measureAllocatedBytes(smallSetup, validateAction);
    final long largeBytes =
        measureAllocatedBytes(largeSetup, validateAction);

    assertSubQuadraticAllocation("CALCITE-7782 ARRAY[...] validation",
        smallN, largeN, smallBytes, largeBytes);
  }

  /**
   * Guards against quadratic {@code RexNode} expansion and allocation when
   * simplifying a multi-branch nullable boolean {@code CASE}
   * (<a href="https://issues.apache.org/jira/browse/CALCITE-8066">[CALCITE-8066]</a>).
   */
  @Test void testBooleanCaseRexSimplifyScaling() {
    final int smallN = 20;
    final int largeN = smallN * 10;

    final RelDataTypeFactory typeFactory =
        new JavaTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
    final RexBuilder rexBuilder = new RexBuilder(typeFactory);
    final RexSimplify simplify =
        new RexSimplify(rexBuilder, RelOptPredicateList.EMPTY, RexUtil.EXECUTOR);

    final RexNode smallCase = buildNullableBooleanCase(rexBuilder, typeFactory, smallN);
    final RexNode largeCase = buildNullableBooleanCase(rexBuilder, typeFactory, largeN);

    // Warm up before measuring allocations.
    simplify.simplifyUnknownAsFalse(smallCase);

    final RexNode[] smallOut = new RexNode[1];
    final long smallBytes =
        measureAllocatedBytes(() -> smallCase,
            node -> smallOut[0] = simplify.simplifyUnknownAsFalse(node));
    final RexNode[] largeOut = new RexNode[1];
    final long largeBytes =
        measureAllocatedBytes(() -> largeCase,
            node -> largeOut[0] = simplify.simplifyUnknownAsFalse(node));

    final int smallNodeCount = countRexNodes(requireNonNull(smallOut[0], "smallOut[0]"));
    final int largeNodeCount = countRexNodes(requireNonNull(largeOut[0], "largeOut[0]"));
    assertThat("small simplified CASE node count", smallNodeCount, greaterThan(0));
    final double nodeRatio = (double) largeNodeCount / smallNodeCount;
    LOGGER.info(
        "CALCITE-8066 RexSimplify CASE (N={} vs {}): nodes={} vs {} (ratio={})",
        smallN, largeN, smallNodeCount, largeNodeCount,
        String.format(Locale.ROOT, "%.2fx", nodeRatio));
    assertThat(
        String.format(Locale.ROOT,
            "CALCITE-8066 output RexNode count scaled super-linearly: N=%d -> %d nodes, "
                + "N=%d -> %d nodes (ratio=%.2fx)",
            smallN, smallNodeCount, largeN, largeNodeCount, nodeRatio),
        nodeRatio, lessThan(MAX_LINEAR_COUNT_RATIO));

    assertSubQuadraticAllocation("CALCITE-8066 RexSimplify boolean CASE",
        smallN, largeN, smallBytes, largeBytes, MAX_CASE_SIMPLIFY_ALLOC_RATIO);
  }

  /**
   * Guards against quadratic linear field-list scans when resolving many fields
   * by name via {@link RelBuilder#fields(Iterable)} on wide tables
   * (<a href="https://issues.apache.org/jira/browse/CALCITE-7953">[CALCITE-7953]</a>).
   *
   * <p>The regression is CPU-bound (linear scans over {@code frame.fields()})
   * rather than allocation-bound, so we count {@link RelDataTypeField#getName()}
   * accesses deterministically (~3N with hash lookup vs ~N^2/2 with linear
   * scans).
   */
  @Test void testRelBuilderWideTableFieldsByNameScaling() {
    final int smallN = 200;
    final int largeN = smallN * 10;

    final WideTableFixture smallFixture = buildWideTableFixture(smallN);
    final WideTableFixture largeFixture = buildWideTableFixture(largeN);

    smallFixture.fieldNameAccesses.set(0L);
    final ImmutableList<RexNode> smallFields =
        smallFixture.builder.fields(smallFixture.fieldNames);
    assertThat(smallFields, hasSize(smallN));
    final long smallAccesses = smallFixture.fieldNameAccesses.get();

    largeFixture.fieldNameAccesses.set(0L);
    final ImmutableList<RexNode> largeFields =
        largeFixture.builder.fields(largeFixture.fieldNames);
    assertThat(largeFields, hasSize(largeN));
    final long largeAccesses = largeFixture.fieldNameAccesses.get();

    assertThat("small wide-table field name accesses", smallAccesses, greaterThan(0L));
    final double accessRatio = (double) largeAccesses / smallAccesses;
    LOGGER.info(
        "CALCITE-7953 RelBuilder.fields(Iterable<String>) (N={} vs {}): "
            + "fieldNameAccesses={} vs {} (ratio={})",
        smallN, largeN, smallAccesses, largeAccesses,
        String.format(Locale.ROOT, "%.2fx", accessRatio));
    assertThat(
        String.format(Locale.ROOT,
            "CALCITE-7953 RelBuilder.fields(Iterable<String>) field-name accesses scaled "
                + "super-linearly: N=%d -> %d accesses, N=%d -> %d accesses (ratio=%.2fx)",
            smallN, smallAccesses, largeN, largeAccesses, accessRatio),
        accessRatio, lessThan(MAX_LINEAR_COUNT_RATIO));
  }

  /**
   * Guards against quadratic JavaCC buffer resizing when parsing a single
   * large SQL token
   * (<a href="https://issues.apache.org/jira/browse/CALCITE-2636">[CALCITE-2636]</a>).
   */
  @Test void testSqlParserLargeQueryScaling() {
    final int smallN = 50_000;
    final int largeN = smallN * 10;

    final String smallSql = buildLargeStringLiteralSql(smallN);
    final String largeSql = buildLargeStringLiteralSql(largeN);

    // Warm up parser classes before measuring allocations.
    parseUnchecked(smallSql);

    final long smallBytes =
        measureAllocatedBytes(() -> smallSql, PerfScalingGuardTest::parseUnchecked);
    final long largeBytes =
        measureAllocatedBytes(() -> largeSql, PerfScalingGuardTest::parseUnchecked);

    assertSubQuadraticAllocation("CALCITE-2636 SqlParser large string literal",
        smallN, largeN, smallBytes, largeBytes);
  }

  /**
   * Guards against quadratic rule re-evaluation and graph re-initialization in
   * {@link HepPlanner} with {@code largePlanMode=true} on a {@code UNION} plan
   * (<a href="https://issues.apache.org/jira/browse/CALCITE-7422">[CALCITE-7422]</a>).
   */
  @Test void testHepPlannerLargePlanModeUnionScaling() {
    final int smallN = 50;
    final int largeN = smallN * 10;

    final RelBuilder builder = createEmpRelBuilder();
    final RelNode smallPlan = buildUnionPlan(builder, smallN);
    final RelNode largePlan = buildUnionPlan(builder, largeN);

    // Warm up planner and rules before measuring.
    optimizeLargeUnionPlan(smallPlan);

    final long[] smallAttemptsHolder = new long[1];
    final long smallBytes =
        measureAllocatedBytes(() -> smallPlan,
            plan -> smallAttemptsHolder[0] = optimizeLargeUnionPlan(plan));
    final long[] largeAttemptsHolder = new long[1];
    final long largeBytes =
        measureAllocatedBytes(() -> largePlan,
            plan -> largeAttemptsHolder[0] = optimizeLargeUnionPlan(plan));

    final long smallAttempts = smallAttemptsHolder[0];
    final long largeAttempts = largeAttemptsHolder[0];
    assertThat("small plan rule attempts", smallAttempts, greaterThan(0L));
    final double attemptRatio = (double) largeAttempts / smallAttempts;
    LOGGER.info(
        "CALCITE-7422 HepPlanner largePlanMode UNION (N={} vs {}): "
            + "attempts={} vs {} (ratio={})",
        smallN, largeN, smallAttempts, largeAttempts,
        String.format(Locale.ROOT, "%.2fx", attemptRatio));
    assertThat(
        String.format(Locale.ROOT,
            "CALCITE-7422 HepPlanner rule attempts scaled super-linearly: "
                + "N=%d -> %d attempts, N=%d -> %d attempts (ratio=%.2fx)",
            smallN, smallAttempts, largeN, largeAttempts, attemptRatio),
        attemptRatio, lessThan(MAX_LINEAR_COUNT_RATIO));

    assertSubQuadraticAllocation("CALCITE-7422 HepPlanner largePlanMode UNION",
        smallN, largeN, smallBytes, largeBytes, MAX_HEP_LARGE_PLAN_ALLOC_RATIO);
  }

  private static String buildStringArraySql(int n) {
    final StringBuilder sb = new StringBuilder(n * 8 + 64);
    sb.append("SELECT ARRAY[");
    for (int i = 0; i < n - 1; i++) {
      sb.append("'v").append(i).append("',");
    }
    // Include one wider string literal so every preceding element triggers
    // CHAR-to-common-type casting in adjustTypeForMultisetConstructor.
    sb.append("'longest_element_trigger']");
    return sb.toString();
  }

  private static RexNode buildNullableBooleanCase(
      RexBuilder rexBuilder, RelDataTypeFactory typeFactory, int n) {
    final RelDataType nullableVarchar =
        typeFactory.createTypeWithNullability(
            typeFactory.createSqlType(SqlTypeName.VARCHAR), true);
    final RexNode inputRef = rexBuilder.makeInputRef(nullableVarchar, 0);
    final RexNode trueLiteral = rexBuilder.makeLiteral(true);
    final RexNode falseLiteral = rexBuilder.makeLiteral(false);

    final List<RexNode> operands = new ArrayList<>(2 * n + 1);
    for (int i = 0; i < n; i++) {
      operands.add(
          rexBuilder.makeCall(SqlStdOperatorTable.EQUALS, inputRef,
              rexBuilder.makeLiteral("K" + i)));
      operands.add(i % 8 == 0 ? trueLiteral : falseLiteral);
    }
    operands.add(falseLiteral);
    return rexBuilder.makeCall(SqlStdOperatorTable.CASE, operands);
  }

  private static int countRexNodes(RexNode node) {
    int count = 1;
    if (node instanceof RexCall) {
      for (RexNode operand : ((RexCall) node).getOperands()) {
        count += countRexNodes(operand);
      }
    }
    return count;
  }

  private static WideTableFixture buildWideTableFixture(int n) {
    final AtomicLong accesses = new AtomicLong();
    final List<String> names = new ArrayList<>(n);
    for (int i = 0; i < n; i++) {
      names.add("C" + i);
    }
    final SchemaPlus rootSchema = Frameworks.createRootSchema(true);
    rootSchema.add("WIDE", new AbstractTable() {
      @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
        final RelDataType intType = typeFactory.createSqlType(SqlTypeName.INTEGER);
        final List<RelDataTypeField> fields = new ArrayList<>(n);
        for (int i = 0; i < n; i++) {
          fields.add(new CountingField(names.get(i), i, intType, accesses));
        }
        // Construct RelRecordType directly so CountingField instances are not
        // replaced by typeFactory canonization.
        return new RelRecordType(StructKind.FULLY_QUALIFIED, fields, false);
      }
    });
    final RelBuilder builder =
        RelBuilder.create(
            Frameworks.newConfigBuilder()
                .defaultSchema(rootSchema)
                .build());
    builder.scan("WIDE");
    return new WideTableFixture(builder, ImmutableList.copyOf(names), accesses);
  }

  private static String buildLargeStringLiteralSql(int literalChars) {
    final StringBuilder sb = new StringBuilder(literalChars + 32);
    sb.append("SELECT '");
    for (int i = 0; i < literalChars; i++) {
      sb.append((char) ('a' + (i % 26)));
    }
    sb.append("' FROM (VALUES (1))");
    return sb.toString();
  }

  private static RelBuilder createEmpRelBuilder() {
    final SchemaPlus rootSchema = Frameworks.createRootSchema(true);
    rootSchema.add("EMP", new AbstractTable() {
      @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
        return typeFactory.builder()
            .add("EMPNO", SqlTypeName.INTEGER)
            .add("ENAME", SqlTypeName.VARCHAR)
            .add("JOB", SqlTypeName.VARCHAR)
            .add("MGR", SqlTypeName.INTEGER)
            .add("HIREDATE", SqlTypeName.DATE)
            .add("SAL", SqlTypeName.INTEGER)
            .add("COMM", SqlTypeName.INTEGER)
            .add("DEPTNO", SqlTypeName.INTEGER)
            .build();
      }
    });
    return RelBuilder.create(
        Frameworks.newConfigBuilder()
            .defaultSchema(rootSchema)
            .build());
  }

  private static RelNode buildUnionPlan(RelBuilder builder, int unionNum) {
    RelNode union = makeSelectBranch(builder, 0);
    for (int i = 1; i <= unionNum; i++) {
      final RelNode right = makeSelectBranch(builder, i);
      union = LogicalUnion.create(ImmutableList.of(union, right), true);
    }
    return union;
  }

  private static RelNode makeSelectBranch(RelBuilder builder, int i) {
    return builder.scan("EMP")
        .filter(
            builder.and(
                builder.equals(builder.field("EMPNO"), builder.literal(i)),
                builder.greaterThanOrEqual(builder.field("MGR"), builder.literal(0)),
                builder.lessThanOrEqual(builder.field("MGR"), builder.literal(0)),
                builder.equals(builder.field("ENAME"), builder.literal("Y")),
                builder.equals(builder.field("SAL"), builder.literal(i))))
        .project(
            builder.field("ENAME"),
            builder.alias(builder.literal(i), "cat_id"),
            builder.alias(builder.literal(String.valueOf(i)), "cat_name"),
            builder.alias(builder.literal(i), "require_free_postage"),
            builder.alias(builder.literal(0), "require_15return"),
            builder.alias(builder.literal(0), "require_48hour"),
            builder.alias(builder.literal(1), "require_insurance"))
        .build();
  }

  private static long optimizeLargeUnionPlan(RelNode root) {
    final HepProgram filterReduce = HepProgram.builder()
        .addMatchOrder(HepMatchOrder.ARBITRARY)
        .addRuleInstance(CoreRules.FILTER_REDUCE_EXPRESSIONS)
        .build();
    final HepProgram projectReduce = HepProgram.builder()
        .addMatchOrder(HepMatchOrder.ARBITRARY)
        .addRuleInstance(CoreRules.PROJECT_REDUCE_EXPRESSIONS)
        .build();

    final HepPlanner planner = new HepPlanner();
    planner.setEnableFiredRulesCache(true);
    planner.setLargePlanMode(true);
    planner.enableRuleAttemptsTracking();
    planner.setRoot(root);

    planner.executeProgram(filterReduce);
    planner.clearRules();
    planner.executeProgram(projectReduce);
    planner.clearRules();

    final RelNode best = planner.buildFinalPlan();
    assertThat(best != null, is(true));

    long totalAttempts = 0L;
    for (Map.Entry<String, Pair<Long, Long>> entry
        : planner.getRuleAttemptsInfo().entrySet()) {
      totalAttempts += entry.getValue().left;
    }
    return totalAttempts;
  }

  private static SqlNode parseUnchecked(String sql) {
    try {
      return SqlParser.create(sql).parseQuery();
    } catch (SqlParseException e) {
      throw new RuntimeException("Failed to parse SQL", e);
    }
  }

  private static <T> long measureAllocatedBytes(
      Supplier<T> setup, Consumer<T> action) {
    final @Nullable ThreadAllocationTracker tracker = TRACKER;
    assumeTrue(tracker != null,
        "JVM does not support per-thread allocation measurement");
    final ThreadAllocationTracker activeTracker =
        requireNonNull(tracker, "tracker");
    final T input = setup.get();
    final long before = activeTracker.currentThreadAllocatedBytes();
    action.accept(input);
    final long after = activeTracker.currentThreadAllocatedBytes();
    return after - before;
  }

  @SuppressWarnings("deprecation")
  private static long currentThreadId() {
    return Thread.currentThread().getId();
  }

  private static void assertSubQuadraticAllocation(
      String label, int smallN, int largeN, long smallBytes, long largeBytes) {
    assertSubQuadraticAllocation(label, smallN, largeN, smallBytes, largeBytes,
        MAX_SUBQUADRATIC_ALLOC_RATIO);
  }

  private static void assertSubQuadraticAllocation(
      String label, int smallN, int largeN, long smallBytes, long largeBytes,
      double maxRatio) {
    assertThat(label + " allocated bytes at N=" + smallN, smallBytes, greaterThan(0L));
    final double ratio = (double) largeBytes / smallBytes;
    LOGGER.info(
        "{} (N={} vs {}): alloc={} B vs {} B (ratio={})",
        label, smallN, largeN, smallBytes, largeBytes,
        String.format(Locale.ROOT, "%.2fx", ratio));
    assertThat(
        String.format(Locale.ROOT,
            "%s allocated bytes scaled super-linearly: N=%d -> %d B, "
                + "N=%d -> %d B (ratio=%.2fx, threshold=%.1fx)",
            label, smallN, smallBytes, largeN, largeBytes,
            ratio, maxRatio),
        ratio, lessThan(maxRatio));
  }

  /**
   * Reflective wrapper around {@code com.sun.management.ThreadMXBean}
   * allocation counters, avoiding direct references to non-portable
   * {@code com.sun.*} types while preferring JDK 14+
   * {@code getCurrentThreadAllocatedBytes()} with Java 8+ fallback.
   */
  private static final class ThreadAllocationTracker {
    private final Object mxBean;
    private final Method getAllocatedBytes;
    private final boolean takesThreadId;

    private ThreadAllocationTracker(Object mxBean, Method getAllocatedBytes,
        boolean takesThreadId) {
      this.mxBean = mxBean;
      this.getAllocatedBytes = getAllocatedBytes;
      this.takesThreadId = takesThreadId;
    }

    static @Nullable ThreadAllocationTracker create() {
      try {
        final ThreadMXBean mxBean = ManagementFactory.getThreadMXBean();
        final Class<?> sunBeanClass =
            Class.forName("com.sun.management.ThreadMXBean");
        if (!sunBeanClass.isInstance(mxBean)) {
          return null;
        }
        final Method isSupported =
            sunBeanClass.getMethod("isThreadAllocatedMemorySupported");
        if (!Boolean.TRUE.equals(isSupported.invoke(mxBean))) {
          return null;
        }
        final Method isEnabled =
            sunBeanClass.getMethod("isThreadAllocatedMemoryEnabled");
        if (!Boolean.TRUE.equals(isEnabled.invoke(mxBean))) {
          final Method setEnabled =
              sunBeanClass.getMethod("setThreadAllocatedMemoryEnabled",
                  boolean.class);
          setEnabled.invoke(mxBean, Boolean.TRUE);
          if (!Boolean.TRUE.equals(isEnabled.invoke(mxBean))) {
            return null;
          }
        }
        try {
          final Method currentMethod =
              sunBeanClass.getMethod("getCurrentThreadAllocatedBytes");
          return new ThreadAllocationTracker(mxBean, currentMethod, false);
        } catch (NoSuchMethodException e) {
          final Method byIdMethod =
              sunBeanClass.getMethod("getThreadAllocatedBytes", long.class);
          return new ThreadAllocationTracker(mxBean, byIdMethod, true);
        }
      } catch (ReflectiveOperationException e) {
        return null;
      }
    }

    long currentThreadAllocatedBytes() {
      try {
        final Object result = takesThreadId
            ? getAllocatedBytes.invoke(mxBean, currentThreadId())
            : getAllocatedBytes.invoke(mxBean);
        return ((Long) requireNonNull(result, "result")).longValue();
      } catch (ReflectiveOperationException e) {
        throw new IllegalStateException(
            "Failed to read thread allocated bytes", e);
      }
    }
  }

  /**
   * {@link RelDataTypeField} subclass that counts every {@link #getName()}
   * (and {@link #getKey()}) invocation so linear field-name scans are detected
   * deterministically without wall-clock timing.
   */
  private static final class CountingField extends RelDataTypeFieldImpl {
    private final AtomicLong accessCount;

    CountingField(String name, int index, RelDataType type,
        AtomicLong accessCount) {
      super(name, index, type);
      this.accessCount = accessCount;
    }

    @Override public String getName() {
      accessCount.incrementAndGet();
      return super.getName();
    }
  }

  /** Holds a pre-built wide table {@link RelBuilder}, names, and counter. */
  private static final class WideTableFixture {
    final RelBuilder builder;
    final ImmutableList<String> fieldNames;
    final AtomicLong fieldNameAccesses;

    WideTableFixture(RelBuilder builder, ImmutableList<String> fieldNames,
        AtomicLong fieldNameAccesses) {
      this.builder = builder;
      this.fieldNames = fieldNames;
      this.fieldNameAccesses = fieldNameAccesses;
    }
  }
}
