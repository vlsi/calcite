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
package org.apache.calcite.adapter.tpch;

import org.apache.calcite.adapter.java.AbstractQueryableTable;
import org.apache.calcite.linq4j.Enumerator;
import org.apache.calcite.linq4j.Linq4j;
import org.apache.calcite.linq4j.QueryProvider;
import org.apache.calcite.linq4j.Queryable;
import org.apache.calcite.rel.type.RelDataType;
import org.apache.calcite.rel.type.RelDataTypeFactory;
import org.apache.calcite.schema.SchemaPlus;
import org.apache.calcite.schema.Statistic;
import org.apache.calcite.schema.Statistics;
import org.apache.calcite.schema.Table;
import org.apache.calcite.schema.impl.AbstractSchema;
import org.apache.calcite.schema.impl.AbstractTableQueryable;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;

import io.prestosql.tpch.TpchColumn;
import io.prestosql.tpch.TpchEntity;
import io.prestosql.tpch.TpchTable;

import java.sql.Date;
import java.util.HashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;

import static java.util.Objects.requireNonNull;

/** Schema that provides TPC-H tables, populated according to a
 * particular scale factor. */
public class TpchSchema extends AbstractSchema {
  private final double scaleFactor;
  private final int part;
  private final int partCount;
  private final boolean columnPrefix;
  private final ImmutableMap<String, Table> tableMap;
  private final ImmutableMap<String, String> columnPrefixes;

  public TpchSchema(double scaleFactor, int part, int partCount,
      boolean columnPrefix) {
    this.scaleFactor = scaleFactor;
    this.part = part;
    this.partCount = partCount;
    this.columnPrefix = columnPrefix;

    final ImmutableMap.Builder<String, Table> builder = ImmutableMap.builder();
    for (TpchTable<?> tpchTable : TpchTable.getTables()) {
      builder.put(tpchTable.getTableName().toUpperCase(Locale.ROOT),
          new TpchQueryableTable(tpchTable));
    }
    this.tableMap = builder.build();

    this.columnPrefixes = ImmutableMap.<String, String>builder()
        .put("LINEITEM", "L_")
        .put("CUSTOMER", "C_")
        .put("SUPPLIER", "S_")
        .put("PARTSUPP", "PS_")
        .put("PART", "P_")
        .put("ORDERS", "O_")
        .put("NATION", "N_")
        .put("REGION", "R_")
        .build();
  }

  @Override protected Map<String, Table> getTableMap() {
    return tableMap;
  }

  /** Nominal TPC-H table row counts at scale factor 1.0 (NATION and REGION
   * are fixed regardless of scale factor). */
  private static final ImmutableMap<String, Double> SCALE1_ROW_COUNTS =
      ImmutableMap.<String, Double>builder()
          .put("REGION", 5.0)
          .put("NATION", 25.0)
          .put("SUPPLIER", 10_000.0)
          .put("CUSTOMER", 150_000.0)
          .put("PART", 200_000.0)
          .put("PARTSUPP", 800_000.0)
          .put("ORDERS", 1_500_000.0)
          .put("LINEITEM", 6_000_000.0)
          .build();

  /** Definition of a table in the TPC-H schema.
   *
   * @param <E> entity type */
  private class TpchQueryableTable<E extends TpchEntity>
      extends AbstractQueryableTable {
    private static final int TYPE_STRING = 0;
    private static final int TYPE_DOUBLE = 1;
    private static final int TYPE_DATE = 2;
    private static final int TYPE_INTEGER = 3;
    private static final int TYPE_LONG = 4;

    private final TpchTable<E> tpchTable;
    private final List<TpchColumn<E>> columns;
    private final int[] columnKinds;
    private final Statistic statistic;

    TpchQueryableTable(TpchTable<E> tpchTable) {
      super(Object[].class);
      this.tpchTable = tpchTable;
      this.columns = ImmutableList.copyOf(tpchTable.getColumns());
      this.columnKinds = new int[columns.size()];
      for (int i = 0; i < columns.size(); i++) {
        final Class<?> type = realType(columns.get(i));
        if (type == String.class) {
          columnKinds[i] = TYPE_STRING;
        } else if (type == Double.class) {
          columnKinds[i] = TYPE_DOUBLE;
        } else if (type == Date.class) {
          columnKinds[i] = TYPE_DATE;
        } else if (type == Integer.class) {
          columnKinds[i] = TYPE_INTEGER;
        } else if (type == Long.class) {
          columnKinds[i] = TYPE_LONG;
        } else {
          throw new AssertionError(type);
        }
      }
      final String upperName = tpchTable.getTableName().toUpperCase(Locale.ROOT);
      final Double baseCount = SCALE1_ROW_COUNTS.get(upperName);
      if (baseCount != null) {
        final double scaled =
            ("REGION".equals(upperName) || "NATION".equals(upperName))
                ? baseCount
                : Math.max(1.0, baseCount * scaleFactor / Math.max(1, partCount));
        this.statistic = Statistics.of(scaled, ImmutableList.of());
      } else {
        this.statistic = Statistics.UNKNOWN;
      }
    }

    @Override public Statistic getStatistic() {
      return statistic;
    }

    @Override public <T> Queryable<T> asQueryable(final QueryProvider queryProvider,
        final SchemaPlus schema, final String tableName) {
      //noinspection unchecked
      return (Queryable) new AbstractTableQueryable<Object[]>(queryProvider,
          schema, this, tableName) {
        @Override public Enumerator<Object[]> enumerator() {
          final Enumerator<E> iterator =
              Linq4j.iterableEnumerator(
                  tpchTable.createGenerator(scaleFactor, part, partCount));
          final Map<String, Date> dateCache = new HashMap<>();
          return new Enumerator<Object[]>() {
            @Override public Object[] current() {
              final E current = iterator.current();
              final int count = columns.size();
              final Object[] objects = new Object[count];
              for (int i = 0; i < count; i++) {
                final TpchColumn<E> column = columns.get(i);
                switch (columnKinds[i]) {
                case TYPE_STRING:
                  objects[i] = column.getString(current);
                  break;
                case TYPE_DOUBLE:
                  objects[i] = column.getDouble(current);
                  break;
                case TYPE_DATE:
                  objects[i] =
                      dateCache.computeIfAbsent(column.getString(current),
                          Date::valueOf);
                  break;
                case TYPE_INTEGER:
                  objects[i] = column.getInteger(current);
                  break;
                case TYPE_LONG:
                  objects[i] = column.getIdentifier(current);
                  break;
                default:
                  throw new AssertionError(columnKinds[i]);
                }
              }
              return objects;
            }

            @Override public boolean moveNext() {
              return iterator.moveNext();
            }

            @Override public void reset() {
              iterator.reset();
            }

            @Override public void close() {
            }
          };
        }
      };
    }

    @Override public RelDataType getRowType(RelDataTypeFactory typeFactory) {
      final RelDataTypeFactory.Builder builder = typeFactory.builder();
      final String prefix;
      if (columnPrefix) {
        final String t = tpchTable.getTableName().toUpperCase(Locale.ROOT);
        prefix =
            requireNonNull(columnPrefixes.get(t),
                () -> "prefix for table " + t);
      } else {
        prefix = "";
      }
      for (TpchColumn<E> column : tpchTable.getColumns()) {
        final String c = (prefix + column.getColumnName())
            .toUpperCase(Locale.ROOT);
        builder.add(c, typeFactory.createJavaType(realType(column)));
      }
      return builder.build();
    }

    private Class<?> realType(TpchColumn<E> column) {
      if (column.getColumnName().endsWith("date")) {
        return java.sql.Date.class;
      }
      switch (column.getType().getBase()) {
      case DATE:
        return java.sql.Date.class;
      case DOUBLE:
        return Double.class;
      case INTEGER:
        return Integer.class;
      case IDENTIFIER:
        return Long.class;
      case VARCHAR:
        return String.class;
      default:
        throw new AssertionError(column.getType());
      }
    }
  }
}
