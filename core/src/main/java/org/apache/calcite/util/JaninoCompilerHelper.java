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
package org.apache.calcite.util;

import com.google.common.cache.Cache;
import com.google.common.cache.CacheBuilder;

import org.codehaus.commons.compiler.CompileException;
import org.codehaus.commons.compiler.CompilerFactoryFactory;
import org.codehaus.commons.compiler.ICompilerFactory;
import org.codehaus.commons.compiler.ISimpleCompiler;
import org.codehaus.commons.compiler.util.reflect.ByteArrayClassLoader;
import org.codehaus.janino.ClassLoaderIClassLoader;
import org.codehaus.janino.CompilerFactory;
import org.codehaus.janino.IClass;
import org.codehaus.janino.IClassLoader;
import org.codehaus.janino.Java;
import org.codehaus.janino.Parser;
import org.codehaus.janino.Scanner;
import org.codehaus.janino.UnitCompiler;
import org.jspecify.annotations.Nullable;

import java.io.IOException;
import java.io.StringReader;
import java.lang.ref.WeakReference;
import java.util.HashMap;
import java.util.Map;
import java.util.concurrent.ExecutionException;

/**
 * Helper for compiling generated Java source code with Janino while caching
 * {@link ICompilerFactory} lookup and per-thread {@link ClassLoaderIClassLoader}
 * reflection metadata across compilations.
 */
public final class JaninoCompilerHelper {
  /** Rotate per-thread {@link ClassLoaderIClassLoader} after this many
   * compilations so negative lookups for unique generated class names remain
   * bounded. */
  private static final int MAX_COMPILES_PER_ICL = 4096;

  private static final Cache<ClassLoader, ICompilerFactory> COMPILER_FACTORIES =
      CacheBuilder.newBuilder()
          .weakKeys()
          .build();

  private static final ThreadLocal<@Nullable CachedIClassLoader> THREAD_ICL =
      new ThreadLocal<>();

  private JaninoCompilerHelper() {
  }

  /**
   * Returns a cached {@link ICompilerFactory} for {@code classLoader}.
   */
  public static ICompilerFactory getCompilerFactory(ClassLoader classLoader) {
    try {
      return COMPILER_FACTORIES.get(classLoader,
          () -> CompilerFactoryFactory.getDefaultCompilerFactory(classLoader));
    } catch (ExecutionException e) {
      throw new IllegalStateException("Unable to instantiate java compiler",
          e.getCause());
    }
  }

  /**
   * Compiles a Java compilation unit and returns a {@link ClassLoader}
   * containing the generated classes.
   *
   * <p>When the default {@link ICompilerFactory} is Janino's
   * {@link CompilerFactory}, reuses a per-thread {@link ClassLoaderIClassLoader}
   * as the parent of a throwaway child {@link IClassLoader} so external class
   * reflection (such as {@code SqlFunctions} and {@code java.lang.*}) is cached
   * while compiled classes are never retained across compilations.
   */
  public static ClassLoader compile(ClassLoader parentClassLoader,
      String sourceCode, boolean debug) throws CompileException {
    final ICompilerFactory compilerFactory = getCompilerFactory(parentClassLoader);
    if (!(compilerFactory instanceof CompilerFactory)) {
      final ISimpleCompiler compiler = compilerFactory.newSimpleCompiler();
      compiler.setParentClassLoader(parentClassLoader);
      if (debug) {
        compiler.setDebuggingInformation(true, true, true);
      }
      compiler.cook(sourceCode);
      return compiler.getClassLoader();
    }

    final IClassLoader parentIcl = getThreadIClassLoader(parentClassLoader);
    final IClassLoader childIcl = new ChildIClassLoader(parentIcl);
    try {
      final Parser parser =
          new Parser(new Scanner(null, new StringReader(sourceCode)));
      final Java.AbstractCompilationUnit acu =
          parser.parseAbstractCompilationUnit();
      final UnitCompiler unitCompiler = new UnitCompiler(acu, childIcl);
      final Map<String, byte[]> bytecodes = new HashMap<>();
      unitCompiler.compileUnit(debug, debug, debug,
          classFile -> bytecodes.put(classFile.getThisClassName(),
              classFile.toByteArray()));
      return new ByteArrayClassLoader(bytecodes, parentClassLoader);
    } catch (IOException e) {
      throw new CompileException("I/O error while parsing generated source",
          null, e);
    } catch (StackOverflowError e) {
      throw new CompileException("Compilation unit is nested too deeply",
          null, e);
    }
  }

  private static ClassLoaderIClassLoader getThreadIClassLoader(
      ClassLoader parentClassLoader) {
    CachedIClassLoader cached = THREAD_ICL.get();
    if (cached != null
        && cached.parentRef.get() == parentClassLoader
        && cached.compileCount < MAX_COMPILES_PER_ICL) {
      cached.compileCount++;
      return cached.icl;
    }
    final ClassLoaderIClassLoader icl =
        new ClassLoaderIClassLoader(parentClassLoader);
    THREAD_ICL.set(new CachedIClassLoader(parentClassLoader, icl));
    return icl;
  }

  /** Per-thread cached {@link ClassLoaderIClassLoader} entry. */
  private static final class CachedIClassLoader {
    final WeakReference<ClassLoader> parentRef;
    final ClassLoaderIClassLoader icl;
    int compileCount;

    CachedIClassLoader(ClassLoader parent, ClassLoaderIClassLoader icl) {
      this.parentRef = new WeakReference<>(parent);
      this.icl = icl;
      this.compileCount = 1;
    }
  }

  /** Throwaway child {@link IClassLoader} that isolates compiled classes from
   * the cached parent {@link ClassLoaderIClassLoader}. */
  private static final class ChildIClassLoader extends IClassLoader {
    ChildIClassLoader(IClassLoader parent) {
      super(parent);
      postConstruct();
    }

    @Override protected @Nullable IClass findIClass(String type) {
      return null;
    }
  }
}
