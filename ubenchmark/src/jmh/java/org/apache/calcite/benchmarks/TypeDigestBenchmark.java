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

import org.apache.calcite.jdbc.JavaTypeFactoryImpl;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.rel.type.RelDataTypeField;
import org.apache.calcite.rel.type.RelDataTypeFieldImpl;
import org.apache.calcite.rel.type.RelDataTypeSystem;
import org.apache.calcite.rel.type.RelRecordType;
import org.apache.calcite.sql.SqlCollation;
import org.apache.calcite.sql.type.SqlTypeName;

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

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

/**
 * Benchmarks {@link RelDataType} construction, canonicalization, and digest
 * comparison under both Calcite's default digest string behavior and with
 * {@code calcite.disable.generate.rel.data.type.digest.string=true}.
 *
 * <p>For {@link #testEquals} and {@link #testEqualsNoDigestString}, the two
 * compared {@link RelRecordType} instances have distinct top-level
 * {@link RelDataTypeFieldImpl} objects so {@code equals()} does not
 * short-circuit on reference identity at either the record or field level.
 * Nested field types remain interned as in production via
 * {@link RelDataTypeFactory}, and {@code hashCode()} is cached on each digest
 * after the first call.
 */
@Fork(value = 1, jvmArgsPrepend = "-Xmx2g")
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Warmup(iterations = 3, time = 1, timeUnit = TimeUnit.SECONDS)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
@State(Scope.Thread)
@Threads(1)
@SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
public class TypeDigestBenchmark {

  @Param({"1", "50", "500", "5000"})
  int topN;

  private RelDataTypeFactory typeFactory;
  private RelDataType varchar;
  private RelDataType leafObj;
  private RelDataType type;
  private RelDataType type2;
  private long uniqueSeq;

  @Setup(Level.Trial)
  public void setup() {
    typeFactory = new JavaTypeFactoryImpl(RelDataTypeSystem.DEFAULT);
    varchar =
        typeFactory.createTypeWithCharsetAndCollation(
            typeFactory.createSqlType(SqlTypeName.VARCHAR, 100),
            StandardCharsets.UTF_8, SqlCollation.IMPLICIT);
    leafObj = typeFactory.builder()
        .add("k", varchar)
        .add("v", varchar)
        .add("attrs", typeFactory.createMapType(varchar, varchar))
        .add("tags", typeFactory.createArrayType(varchar, -1))
        .build();
    uniqueSeq = 0L;

    RelDataType canonical = buildNestedType(topN, "");
    // Construct two distinct, structurally equal RelRecordType instances with
    // distinct RelDataTypeFieldImpl objects so equals() exercises real digest
    // and field comparison rather than reference identity. Nested field types
    // remain interned via RelDataTypeFactory as in production.
    List<RelDataTypeField> fields1 = copyFields(canonical.getFieldList());
    List<RelDataTypeField> fields2 = copyFields(canonical.getFieldList());
    type =
        new RelRecordType(canonical.getStructKind(), fields1,
            canonical.isNullable());
    type2 =
        new RelRecordType(canonical.getStructKind(), fields2,
            canonical.isNullable());
  }

  private static List<RelDataTypeField> copyFields(List<RelDataTypeField> fields) {
    List<RelDataTypeField> copy = new ArrayList<>(fields.size());
    for (RelDataTypeField field : fields) {
      copy.add(
          new RelDataTypeFieldImpl(field.getName(), field.getIndex(),
              field.getType()));
    }
    return copy;
  }

  private RelDataType buildNestedType(int n, String lastFieldSuffix) {
    final RelDataTypeFactory.Builder root = typeFactory.builder();
    for (int i = 0; i < n; i++) {
      int depth = 1 + (i % 4);
      RelDataType t = leafObj;

      for (int d = 0; d < depth; d++) {
        RelDataType arrObj = typeFactory.createArrayType(t, -1);
        RelDataType mapObj = typeFactory.createMapType(varchar, t);

        t = typeFactory.builder()
            .add("lvl" + d, t)
            .add("arr" + d, arrObj)
            .add("map" + d, mapObj)
            .add("s" + d, varchar)
            .build();
      }

      String fieldName = (i == n - 1 && !lastFieldSuffix.isEmpty())
          ? "f" + i + "_" + lastFieldSuffix
          : "f" + i;
      if ((i % 11) == 0) {
        root.add(fieldName, typeFactory.createArrayType(t, -1));
      } else if ((i % 11) == 1) {
        root.add(fieldName, typeFactory.createMapType(varchar, t));
      } else {
        root.add(fieldName, t);
      }
    }

    return root.build();
  }

  /**
   * Benchmarks {@code hashCode}/{@code equals} on two distinct, structurally
   * equal composite types under Calcite's default digest string behavior.
   */
  @Benchmark
  public boolean testEquals() {
    return type.hashCode() == type2.hashCode() && type.equals(type2);
  }

  /**
   * Benchmarks {@code hashCode}/{@code equals} on two distinct, structurally
   * equal composite types with eager digest string generation disabled.
   */
  @Benchmark
  @Fork(value = 1, jvmArgsPrepend = {
      "-Xmx2g",
      "-Dcalcite.disable.generate.rel.data.type.digest.string=true"
  })
  public boolean testEqualsNoDigestString() {
    return type.hashCode() == type2.hashCode() && type.equals(type2);
  }

  /**
   * Benchmarks composite {@link RelDataType} construction and canonicalization
   * on a {@link RelDataTypeFactory} under Calcite's default digest string
   * behavior.
   */
  @Benchmark
  public RelDataType createType() {
    return buildNestedType(topN, Long.toString(uniqueSeq++));
  }

  /**
   * Benchmarks composite {@link RelDataType} construction and canonicalization
   * on a {@link RelDataTypeFactory} with eager digest string generation
   * disabled.
   */
  @Benchmark
  @Fork(value = 1, jvmArgsPrepend = {
      "-Xmx2g",
      "-Dcalcite.disable.generate.rel.data.type.digest.string=true"
  })
  public RelDataType createTypeNoDigestString() {
    return buildNestedType(topN, Long.toString(uniqueSeq++));
  }

  public static void main(String[] args) throws RunnerException {
    Options opt = new OptionsBuilder()
        .include(TypeDigestBenchmark.class.getSimpleName())
        .detectJvmArgs()
        .build();

    new Runner(opt).run();
  }
}
