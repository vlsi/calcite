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

import org.apache.calcite.sql.SqlNode;
import org.apache.calcite.sql.parser.SqlParseException;
import org.apache.calcite.sql.parser.SqlParser;
import org.apache.calcite.sql.parser.SqlParserUtil;
import org.apache.calcite.sql.parser.StringAndPos;
import org.apache.calcite.sql.test.SqlOperatorFixture;
import org.apache.calcite.sql.test.SqlTestFactory;
import org.apache.calcite.sql.test.SqlTests;
import org.apache.calcite.util.Litmus;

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
            && original.equalsDeep(reparsed, Litmus.IGNORE)) {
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
  }
}
