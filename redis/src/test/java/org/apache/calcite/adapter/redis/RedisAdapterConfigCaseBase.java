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
package org.apache.calcite.adapter.redis;

import org.apache.calcite.test.CalciteAssert;

import org.junit.jupiter.api.Test;

/**
 * Tests validation of Redis adapter table configurations.
 */
public class RedisAdapterConfigCaseBase {

  private static String modelJson(String dataFormat, String fieldsJson) {
    return "{"
        + "  \"version\": \"1.0\","
        + "  \"defaultSchema\": \"foodmart\","
        + "  \"schemas\": ["
        + "    {"
        + "      \"type\": \"custom\","
        + "      \"name\": \"foodmart\","
        + "      \"factory\": \"org.apache.calcite.adapter.redis.RedisSchemaFactory\","
        + "      \"operand\": {"
        + "        \"host\": \"localhost\","
        + "        \"port\": 6379,"
        + "        \"database\": 0,"
        + "        \"password\": \"\""
        + "      },"
        + "      \"tables\": ["
        + "        {"
        + "          \"name\": \"csv_05\","
        + "          \"type\": \"custom\","
        + "          \"factory\": \"org.apache.calcite.adapter.redis.RedisTableFactory\","
        + "          \"operand\": {"
        + "            \"dataFormat\": \"" + dataFormat + "\","
        + "            \"keyDelimiter\": \":\","
        + "            \"fields\": " + fieldsJson
        + "          }"
        + "        }"
        + "      ]"
        + "    }"
        + "  ]"
        + "}";
  }

  private static final String DEFAULT_FIELDS = "["
      + "{\"name\": \"DEPTNO\", \"type\": \"varchar\", \"mapping\": 0},"
      + "{\"name\": \"NAME\", \"type\": \"varchar\", \"mapping\": 1}"
      + "]";

  /** Test case for
   * <a href="https://issues.apache.org/jira/browse/CALCITE-7388">[CALCITE-7388]
   * Redis Adapter operand config should not support empty string</a>. */
  @Test void testValidCsvConfigConnects() throws Exception {
    CalciteAssert.model(modelJson("csv", DEFAULT_FIELDS))
        .connect()
        .close();
  }

  /** Test case for
   * <a href="https://issues.apache.org/jira/browse/CALCITE-7388">[CALCITE-7388]
   * Redis Adapter operand config should not support empty string</a>. */
  @Test void testDataFormatEmptyException() {
    CalciteAssert.model(modelJson("", DEFAULT_FIELDS))
        .connectThrows("dataFormat is invalid, it must be raw, csv or json");
  }

  /** Test case for
   * <a href="https://issues.apache.org/jira/browse/CALCITE-7388">[CALCITE-7388]
   * Redis Adapter operand config should not support empty string</a>. */
  @Test void testDataFieldsEmptyException() {
    CalciteAssert.model(modelJson("csv", "[]"))
        .connectThrows("fields is null");
  }

  /** Test case for
   * <a href="https://issues.apache.org/jira/browse/CALCITE-7388">[CALCITE-7388]
   * Redis Adapter operand config should not support empty string</a>. */
  @Test void testDataFormatInvalidException() {
    CalciteAssert.model(modelJson("CSV", DEFAULT_FIELDS))
        .connectThrows("dataFormat is invalid, it must be raw, csv or json");
  }
}
