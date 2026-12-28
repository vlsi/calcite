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
package org.apache.calcite.rex;

import org.apache.calcite.DataContext;
import org.apache.calcite.config.CalciteSystemProperty;
import org.apache.calcite.linq4j.function.Function1;
import org.apache.calcite.runtime.Hook;
import org.apache.calcite.runtime.Utilities;
import org.apache.calcite.util.JaninoCompilerHelper;
import org.apache.calcite.util.Pair;

import com.google.common.cache.Cache;
import com.google.common.cache.CacheBuilder;
import com.google.common.util.concurrent.UncheckedExecutionException;

import org.codehaus.commons.compiler.CompileException;
import org.jspecify.annotations.Nullable;

import java.io.Serializable;
import java.lang.reflect.Constructor;
import java.lang.reflect.InvocationTargetException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.concurrent.ExecutionException;

import static java.util.Objects.requireNonNull;

/**
 * Result of compiling code generated from a {@link RexNode} expression.
 */
public class RexExecutable {
  private static final String GENERATED_CLASS_NAME = "Reducer";

  private static final Cache<String, Function1<DataContext, @Nullable Object @Nullable []>>
      EXECUTABLE_CACHE = CacheBuilder.newBuilder()
          .concurrencyLevel(CalciteSystemProperty.BINDABLE_CACHE_CONCURRENCY_LEVEL.value())
          .maximumSize(CalciteSystemProperty.BINDABLE_CACHE_MAX_SIZE.value())
          .build();

  private final Function1<DataContext, @Nullable Object @Nullable []> compiledFunction;
  private final String code;
  private @Nullable DataContext dataContext;

  public RexExecutable(String code, Object reason) {
    this.code = code;
    this.compiledFunction = compile(code, reason);
  }

  private static Function1<DataContext, @Nullable Object @Nullable []> compile(String code,
      Object reason) {
    if (CalciteSystemProperty.BINDABLE_CACHE_MAX_SIZE.value() != 0) {
      try {
        return EXECUTABLE_CACHE.get(code, () -> compileUncached(code, reason));
      } catch (ExecutionException | UncheckedExecutionException e) {
        final Throwable cause = e.getCause();
        if (cause instanceof RuntimeException) {
          throw (RuntimeException) cause;
        }
        throw new RuntimeException("While compiling " + reason, cause);
      }
    }
    return compileUncached(code, reason);
  }

  private static Function1<DataContext, @Nullable Object @Nullable []> compileUncached(String code,
      Object reason) {
    try {
      final ClassLoader classLoader =
          requireNonNull(RexExecutable.class.getClassLoader(), "classLoader");
      final String source = "public final class " + GENERATED_CLASS_NAME
          + " extends " + Utilities.class.getCanonicalName()
          + " implements " + Function1.class.getCanonicalName()
          + ", " + Serializable.class.getCanonicalName()
          + " {\n"
          + code
          + "\n}";
      final ClassLoader compiledClassLoader =
          JaninoCompilerHelper.compile(classLoader, source,
              CalciteSystemProperty.DEBUG.value());
      final Class<?> c = compiledClassLoader.loadClass(GENERATED_CLASS_NAME);
      //noinspection unchecked
      final Constructor<Function1<DataContext, @Nullable Object @Nullable []>> constructor =
          (Constructor<Function1<DataContext, @Nullable Object @Nullable []>>)
              c.getConstructor();
      return constructor.newInstance();
    } catch (CompileException | ClassNotFoundException | InstantiationException
        | IllegalAccessException | InvocationTargetException
        | NoSuchMethodException e) {
      throw new RuntimeException("While compiling " + reason, e);
    }
  }

  public void setDataContext(DataContext dataContext) {
    this.dataContext = dataContext;
  }

  public void reduce(RexBuilder rexBuilder, List<RexNode> constExps,
      List<RexNode> reducedValues) {
    @Nullable Object[] values;
    try {
      values = execute();
      if (values == null) {
        reducedValues.addAll(constExps);
        values = new Object[constExps.size()];
      } else {
        assert values.length == constExps.size();
        final List<RexNode> successfullyReduced = new ArrayList<>(constExps.size());
        final List<@Nullable Object> valueList = Arrays.asList(values);
        for (Pair<RexNode, Object> value : Pair.zip(constExps, valueList)) {
          successfullyReduced.add(
              rexBuilder.makeLiteral(value.right, value.left.getType(), true));
        }
        assert successfullyReduced.size() == constExps.size();
        reducedValues.addAll(successfullyReduced);
      }
    } catch (RuntimeException e) {
      // One or more of the expressions failed.
      // Don't reduce any of the expressions.
      reducedValues.addAll(constExps);
      values = new Object[constExps.size()];
    }
    Hook.EXPRESSION_REDUCER.run(Pair.of(code, values));
  }

  public Function1<DataContext, @Nullable Object @Nullable []> getFunction() {
    return compiledFunction;
  }

  public @Nullable Object @Nullable [] execute() {
    return compiledFunction.apply(requireNonNull(dataContext, "dataContext"));
  }

  public String getSource() {
    return code;
  }
}
