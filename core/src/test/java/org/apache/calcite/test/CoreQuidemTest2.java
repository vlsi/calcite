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

import org.apache.calcite.config.CalciteConnectionProperty;

import com.google.common.collect.ImmutableSet;

import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Set;

/**
 * Test that runs Quidem files with the top-down decorrelator enabled.
 */
public class CoreQuidemTest2 extends CoreQuidemTest {
  /**
   * Scripts whose queries never produce subqueries, correlations, or
   * {@code LEFT_MARK} joins. With the no-correlation early exit in
   * {@link org.apache.calcite.sql2rel.TopDownGeneralDecorrelator}, running them
   * a second time here executes the exact same code paths as
   * {@link CoreQuidemTest}. {@link CoreQuidemTest#checkRun(String)} enforces
   * this invariant so any newly added subquery fails fast if a file stays here.
   */
  static final Set<String> NON_DECORRELATOR_FILES =
      ImmutableSet.of(
          "sql/agg-reduce.iq",
          "sql/aliasing.iq",
          "sql/cast-with-format.iq",
          "sql/cast.iq",
          "sql/dual-table-query.iq",
          "sql/dummy.iq",
          "sql/fetch.iq",
          "sql/functions.iq",
          "sql/interpreter.iq",
          "sql/join-agg-transpose.iq",
          "sql/map-equality.iq",
          "sql/match.iq",
          "sql/offset.iq",
          "sql/operator.iq",
          "sql/outer.iq",
          "sql/planner.iq",
          "sql/qualify.iq",
          "sql/sequence.iq",
          "sql/sort.iq",
          "sql/stream.iq",
          "sql/tablesample.iq",
          "sql/unsigned.iq",
          "sql/variant.iq");

  /** Runs a test from the command line.
   *
   * <p>For example:
   *
   * <blockquote>
   *   <code>java CoreQuidemTest2 sql/dummy.iq</code>
   * </blockquote> */
  public static void main(String[] args) throws Exception {
    for (String arg : args) {
      new CoreQuidemTest2().test(arg);
    }
  }

  @Override protected Collection<String> data() {
    final List<String> paths = new ArrayList<>();
    for (String path : super.data()) {
      if (!NON_DECORRELATOR_FILES.contains(path)) {
        paths.add(path);
      }
    }
    return paths;
  }

  @Override protected CalciteAssert.AssertThat customize(CalciteAssert.AssertThat assertThat) {
    return super.customize(assertThat)
        .with(CalciteConnectionProperty.TOPDOWN_GENERAL_DECORRELATION_ENABLED, true);
  }

  @Override protected boolean useTopDownGeneralDecorrelator() {
    return true;
  }
}
