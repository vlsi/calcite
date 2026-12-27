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

import org.apache.calcite.sql.SqlAbstractDateTimeLiteral;
import org.apache.calcite.sql.SqlCall;
import org.apache.calcite.sql.SqlDataTypeSpec;
import org.apache.calcite.sql.SqlIdentifier;
import org.apache.calcite.sql.SqlLiteral;
import org.apache.calcite.sql.SqlNode;
import org.apache.calcite.sql.SqlNodeList;
import org.apache.calcite.sql.SqlNumericLiteral;
import org.apache.calcite.sql.parser.SqlParseException;
import org.apache.calcite.sql.parser.SqlParser;
import org.apache.calcite.sql.parser.SqlParserUtil;
import org.apache.calcite.sql.parser.StringAndPos;
import org.apache.calcite.sql.test.SqlOperatorFixture;
import org.apache.calcite.sql.test.SqlTestFactory;
import org.apache.calcite.sql.test.SqlTests;
import org.apache.calcite.util.Litmus;

import org.jspecify.annotations.Nullable;

import java.util.List;
import java.util.Objects;
import java.util.function.Consumer;
import java.util.function.UnaryOperator;

/**
 * Version of a SqlOperatorTest which first parses and unparses
 * the test program before executing it. Although similar to
 * {@link org.apache.calcite.sql.parser.SqlUnParserTest},
 * this test also validates the code after unparsing.
 */
@SuppressWarnings("JavadocReference")
public class SqlOperatorUnparseTest extends CalciteSqlOperatorTest {
  /** Fixture that runs an operator test after parsing and unparsing a query. */
  static class SqlOperatorFixtureUnparseImpl extends SqlOperatorFixtureImpl {
    SqlOperatorFixtureUnparseImpl(SqlTestFactory factory, boolean brokenTestsEnabled) {
      super(factory, new UnparseTester(factory), brokenTestsEnabled);
    }

    SqlOperatorFixtureUnparseImpl(SqlTestFactory factory) {
      this(factory, false);
    }

    public static final SqlOperatorFixtureImpl DEFAULT =
        new SqlOperatorFixtureUnparseImpl(SqlTestFactory.INSTANCE);

    @Override public SqlOperatorFixture withFactory(UnaryOperator<SqlTestFactory> transform) {
      return new SqlOperatorFixtureUnparseImpl(transform.apply(getFactory()),
          brokenTestsEnabled());
    }

    @Override public SqlOperatorFixture withBrokenTestsEnabled(boolean enableBrokenTests) {
      return new SqlOperatorFixtureUnparseImpl(getFactory(), enableBrokenTests);
    }
  }

  @Override protected SqlOperatorFixture fixture() {
    return SqlOperatorFixtureUnparseImpl.DEFAULT;
  }

  /** A tester which parses, unparses, and then tests a query. */
  static class UnparseTester extends TesterImpl {
    public final SqlTestFactory factory;

    UnparseTester(SqlTestFactory factory) {
      this.factory = factory;
    }

    @Override public void forEachQuery(
        SqlTestFactory factory, String expressionWithCarets, Consumer<String> consumer) {
      String query = buildQuery2(factory, expressionWithCarets);
      query = SqlParserUtil.escapeCarets(query);
      consumer.accept(query);
    }

    @Override public void check(
        SqlTestFactory factory, String queryWithCarets, TypeChecker typeChecker,
        ParameterChecker parameterChecker, ResultChecker resultChecker) {
      try {
        final StringAndPos sap = StringAndPos.of(queryWithCarets);
        final SqlParser parser = this.factory.createParser(sap.sql);
        final SqlNode original = parser.parseStmt();
        final String optSql =
            original.toSqlString(c -> c.withClauseStartsLine(false)).getSql();
        final String optQuery = SqlParserUtil.escapeCarets(optSql);
        final SqlNode reparsed = this.factory.createParser(optSql).parseStmt();
        if (resultChecker != SqlTests.ANY_RESULT_CHECKER
            && astSemanticallyEqual(original, reparsed)) {
          // CalciteSqlOperatorTest already executes this AST; validate the unparsed query
          // without repeating JDBC execution and Janino compilation.
          checkValidationOnly(factory, optQuery, typeChecker, parameterChecker, resultChecker);
        } else {
          super.check(factory, optQuery, typeChecker, parameterChecker, resultChecker);
        }
      } catch (SqlParseException e) {
        throw new RuntimeException(e);
      }
    }

    /** Compares two SQL ASTs more strictly than {@link SqlNode#equalsDeep},
     * checking literal types/precision/exactness, data type nullability,
     * identifier collations, and operator identity. */
    private static boolean astSemanticallyEqual(@Nullable SqlNode a,
        @Nullable SqlNode b) {
      if (a == b) {
        return true;
      }
      if (a == null || b == null || a.getClass() != b.getClass()) {
        return false;
      }
      if (a instanceof SqlNumericLiteral) {
        final SqlNumericLiteral na = (SqlNumericLiteral) a;
        final SqlNumericLiteral nb = (SqlNumericLiteral) b;
        return na.getTypeName() == nb.getTypeName()
            && na.isExact() == nb.isExact()
            && Objects.equals(na.getPrec(), nb.getPrec())
            && Objects.equals(na.getScale(), nb.getScale())
            && Objects.equals(na.getValue(), nb.getValue());
      }
      if (a instanceof SqlAbstractDateTimeLiteral) {
        final SqlAbstractDateTimeLiteral da = (SqlAbstractDateTimeLiteral) a;
        final SqlAbstractDateTimeLiteral db = (SqlAbstractDateTimeLiteral) b;
        return da.getTypeName() == db.getTypeName()
            && da.getPrec() == db.getPrec()
            && Objects.equals(da.getValue(), db.getValue());
      }
      if (a instanceof SqlLiteral) {
        final SqlLiteral la = (SqlLiteral) a;
        final SqlLiteral lb = (SqlLiteral) b;
        return la.getTypeName() == lb.getTypeName()
            && Objects.equals(la.getValue(), lb.getValue());
      }
      if (a instanceof SqlIdentifier) {
        final SqlIdentifier ia = (SqlIdentifier) a;
        final SqlIdentifier ib = (SqlIdentifier) b;
        return ia.names.equals(ib.names)
            && ia.isStar() == ib.isStar()
            && Objects.equals(ia.getCollation(), ib.getCollation());
      }
      if (a instanceof SqlDataTypeSpec) {
        final SqlDataTypeSpec ta = (SqlDataTypeSpec) a;
        final SqlDataTypeSpec tb = (SqlDataTypeSpec) b;
        return Objects.equals(ta.getNullable(), tb.getNullable())
            && ta.equalsDeep(tb, Litmus.IGNORE);
      }
      if (a instanceof SqlNodeList) {
        final List<SqlNode> la = ((SqlNodeList) a).getList();
        final List<SqlNode> lb = ((SqlNodeList) b).getList();
        if (la.size() != lb.size()) {
          return false;
        }
        for (int i = 0; i < la.size(); i++) {
          if (!astSemanticallyEqual(la.get(i), lb.get(i))) {
            return false;
          }
        }
        return true;
      }
      if (a instanceof SqlCall) {
        final SqlCall ca = (SqlCall) a;
        final SqlCall cb = (SqlCall) b;
        if (!ca.getOperator().equals(cb.getOperator())) {
          return false;
        }
        final List<SqlNode> oa = ca.getOperandList();
        final List<SqlNode> ob = cb.getOperandList();
        if (oa.size() != ob.size()) {
          return false;
        }
        for (int i = 0; i < oa.size(); i++) {
          if (!astSemanticallyEqual(oa.get(i), ob.get(i))) {
            return false;
          }
        }
        return true;
      }
      return a.equalsDeep(b, Litmus.IGNORE);
    }
  }
}
