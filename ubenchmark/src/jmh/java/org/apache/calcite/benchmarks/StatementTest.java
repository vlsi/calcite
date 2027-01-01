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

import org.apache.calcite.adapter.java.ReflectiveSchema;
import org.apache.calcite.jdbc.CalciteConnection;
import org.apache.calcite.schema.SchemaPlus;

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
import org.openjdk.jmh.annotations.TearDown;
import org.openjdk.jmh.annotations.Threads;
import org.openjdk.jmh.annotations.Warmup;

import java.sql.Connection;
import java.sql.DriverManager;
import java.sql.PreparedStatement;
import java.sql.ResultSet;
import java.sql.SQLException;
import java.sql.Statement;
import java.util.ArrayList;
import java.util.List;
import java.util.Properties;
import java.util.concurrent.TimeUnit;

/**
 * Compares {@link java.sql.Statement} vs {@link java.sql.PreparedStatement}
 * across configurable table sizes.
 *
 * <p>Each query targets the deterministic middle row ({@code rowCount / 2}) so
 * linear-scan work is repeatable across iterations without inter-iteration
 * row-position variance.
 */
@Fork(1)
@Warmup(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Measurement(iterations = 5, time = 1, timeUnit = TimeUnit.SECONDS)
@Threads(1)
@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MICROSECONDS)
public class StatementTest {

  /**
   * Connection to be used during tests.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class HrConnection {
    @Param({"10", "1000"})
    int rowCount;

    Connection con;
    HrSchema hr;
    int id;

    @Setup(Level.Trial)
    public void setupConnection() throws SQLException {
      hr = new HrSchema(rowCount);
      try {
        Class.forName("org.apache.calcite.jdbc.Driver");
      } catch (ClassNotFoundException e) {
        throw new IllegalStateException(e);
      }

      Properties info = new Properties();
      info.put("lex", "JAVA");
      info.put("quoting", "DOUBLE_QUOTE");
      con = DriverManager.getConnection("jdbc:calcite:", info);
      CalciteConnection calciteConnection = con.unwrap(CalciteConnection.class);
      final SchemaPlus rootSchema = calciteConnection.getRootSchema();
      rootSchema.add("hr", new ReflectiveSchema(hr));
      calciteConnection.setSchema("hr");
      id = hr.emps[rowCount / 2].empid;
    }

    @TearDown(Level.Trial)
    public void tearDownConnection() {
      closeResources();
      if (con != null) {
        try {
          con.close();
        } catch (SQLException e) {
          // ignore
        }
      }
    }

    /** Hook for subclasses to close statement resources before the connection closes. */
    protected void closeResources() {
    }
  }

  /**
   * Tests performance of reused execution of prepared statement.
   *
   * <p>Uses a separately named {@code @Setup(Level.Trial)} method so JMH runs
   * {@link #setupConnection()} once before {@link #setupPreparedStatement()},
   * and overrides {@link #closeResources()} so {@link #ps} is closed once
   * before {@link #con} in {@link #tearDownConnection()}.
   */
  @State(Scope.Thread)
  @SuppressWarnings("NullAway.Init") // JMH sets the fields via @Setup and @Param
  public static class HrPreparedStatement extends HrConnection {
    PreparedStatement ps;

    @Setup(Level.Trial)
    public void setupPreparedStatement() throws SQLException {
      ps = con.prepareStatement("select name from emps where empid = ?");
    }

    @Override protected void closeResources() {
      close(null, ps);
    }
  }

  @Benchmark
  public @Nullable String prepareBindExecute(HrConnection state) throws SQLException {
    Connection con = state.con;
    Statement st = null;
    ResultSet rs = null;
    String ename = null;
    try {
      final PreparedStatement ps =
          con.prepareStatement("select name from emps where empid = ?");
      st = ps;
      ps.setInt(1, state.id);
      rs = ps.executeQuery();
      rs.next();
      ename = rs.getString(1);
    } finally {
      close(rs, st);
    }
    return ename;
  }

  @Benchmark
  public @Nullable String bindExecute(HrPreparedStatement state)
      throws SQLException {
    PreparedStatement st = state.ps;
    ResultSet rs = null;
    String ename = null;
    try {
      st.setInt(1, state.id);
      rs = st.executeQuery();
      rs.next();
      ename = rs.getString(1);
    } finally {
      close(rs, null); // Statement is not closed
    }
    return ename;
  }

  @Benchmark
  public @Nullable String executeQuery(HrConnection state) throws SQLException {
    Connection con = state.con;
    Statement st = null;
    ResultSet rs = null;
    String ename = null;
    try {
      st = con.createStatement();
      rs = st.executeQuery("select name from emps where empid = " + state.id);
      rs.next();
      ename = rs.getString(1);
    } finally {
      close(rs, st);
    }
    return ename;
  }

  private static void close(@Nullable ResultSet rs, @Nullable Statement st) {
    if (rs != null) {
      try {
        rs.close();
      } catch (SQLException e) {
        // ignore
      }
    }
    if (st != null) {
      try {
        st.close();
      } catch (SQLException e) {
        // ignore
      }
    }
  }

  /** Pojo schema containing "emps" and "depts" tables. */
  public static class HrSchema {
    public final Employee[] emps;
    public final Department[] depts;

    public HrSchema(int rowCount) {
      this.emps = new Employee[rowCount];
      List<Employee> sales = new ArrayList<>();
      List<Employee> marketing = new ArrayList<>();
      List<Employee> hrDept = new ArrayList<>();
      for (int i = 0; i < rowCount; i++) {
        int deptno = ((i % 3) + 1) * 10;
        Integer commission = (i % 4 == 0) ? null : 250 * (i % 4);
        Employee emp =
            new Employee(100 + i * 10, deptno, "Emp" + i,
                5000f + (i % 50) * 100f, commission);
        emps[i] = emp;
        if (deptno == 10) {
          sales.add(emp);
        } else if (deptno == 20) {
          marketing.add(emp);
        } else {
          hrDept.add(emp);
        }
      }
      this.depts = new Department[]{
          new Department(10, "Sales", sales),
          new Department(20, "Marketing", marketing),
          new Department(30, "HR", hrDept),
      };
    }

    @Override public String toString() {
      return "HrSchema";
    }
  }

  /** Employee record. */
  public static class Employee {
    public final int empid;
    public final int deptno;
    public final String name;
    public final float salary;
    public final @Nullable Integer commission;

    public Employee(int empid, int deptno, String name, float salary,
        @Nullable Integer commission) {
      this.empid = empid;
      this.deptno = deptno;
      this.name = name;
      this.salary = salary;
      this.commission = commission;
    }

    @Override public String toString() {
      return "Employee [empid: " + empid + ", deptno: " + deptno
          + ", name: " + name + "]";
    }
  }

  /** Department record. */
  public static class Department {
    public final int deptno;
    public final String name;
    public final List<Employee> employees;

    public Department(
        int deptno, String name, List<Employee> employees) {
      this.deptno = deptno;
      this.name = name;
      this.employees = employees;
    }

    @Override public String toString() {
      return "Department [deptno: " + deptno + ", name: " + name
          + ", employees: " + employees + "]";
    }
  }
}
