<!--
{% comment %}
Licensed to the Apache Software Foundation (ASF) under one or more
contributor license agreements.  See the NOTICE file distributed with
this work for additional information regarding copyright ownership.
The ASF licenses this file to you under the Apache License, Version 2.0
(the "License"); you may not use this file except in compliance with
the License.  You may obtain a copy of the License at

http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
{% endcomment %}
-->
# Micro-benchmarks

This directory, `ubenchmark`, contains micro-benchmarks written using
the [jmh](https://openjdk.org/projects/code-tools/jmh/) framework.

The benchmarks are tools for development and are not distributed as
Calcite artifacts. (Besides, jmh's license does not allow that.)

## Benchmark suites

Pre-configured suites are available as Gradle tasks (these use fixed presets and
ignore `-Pjmh.*` properties; use `:ubenchmark:jmh` for custom `-Pjmh.*` runs):

* **Smoke check** (fast single-shot verification across all benchmarks, also run in CI):
  ```bash
  ./gradlew :ubenchmark:jmhSmoke
  ```
* **PR baseline suite** (curated subset with GC profiling and JSON output in
  `ubenchmark/build/results/jmh/pr-results.json`):
  ```bash
  ./gradlew :ubenchmark:jmhPr
  ```
* **Weekly suite** (broader multi-fork sweep with GC profiling and JSON output in
  `ubenchmark/build/results/jmh/weekly-results.json`):
  ```bash
  ./gradlew :ubenchmark:jmhWeekly
  ```

## Running custom benchmarks

To run all benchmarks with their default annotations:
```bash
./gradlew :ubenchmark:jmh
```

To run one (or a few) benchmark(s):
```bash
./gradlew :ubenchmark:jmh -Pjmh.includes=ParserInstantiationBenchmark
```

The `jmh.includes` property accepts one or more comma-separated regular expressions
for benchmarks to execute. Additional Gradle properties are passed through to the
`jmh-gradle-plugin` [configuration options](https://github.com/melix/jmh-gradle-plugin#configuration-options):

* `jmh.includes`, `jmh.excludes` (comma-separated regexes)
* `jmh.profilers` (comma-separated JMH profilers, e.g., `gc`, `jfr`, `async`)
* `jmh.resultFormat` (`TEXT`, `CSV`, `SCSV`, `JSON`, `LATEX`), `jmh.resultsFile`
* `jmh.forks` (alias: `jmh.fork`), `jmh.warmupForks`, `jmh.warmupIterations`, `jmh.iterations`
* `jmh.warmup`, `jmh.timeOnIteration`, `jmh.benchmarkMode`, `jmh.timeUnit`, `jmh.threads`
* `jmh.failOnError`, `jmh.forceGC`, `jmh.verbosity`
* `jmh.jvmArgs`, `jmh.jvmArgsAppend`, `jmh.jvmArgsPrepend` (whitespace-separated)
* `jmh.params` (`;` separated `name=val1,val2` entries, e.g., `-Pjmh.params="unionNum=100;setOp=UNION"`)

### Profiling and JSON output

Enable JMH's built-in profilers via `-Pjmh.profilers`:

```bash
# Allocation profiling (GCProfiler)
./gradlew :ubenchmark:jmh -Pjmh.includes=ParserBenchmark -Pjmh.profilers=gc

# JDK Flight Recorder (built into JMH)
./gradlew :ubenchmark:jmh -Pjmh.includes=ParserBenchmark -Pjmh.profilers=gc,jfr

# async-profiler (requires libasyncProfiler installed on the host)
./gradlew :ubenchmark:jmh -Pjmh.includes=ParserBenchmark -Pjmh.profilers="async:output=flamegraph"
```

Write machine-readable JSON results:

```bash
./gradlew :ubenchmark:jmh \
  -Pjmh.includes=ParserBenchmark \
  -Pjmh.profilers=gc \
  -Pjmh.resultFormat=JSON \
  -Pjmh.resultsFile=build/results/jmh/parser-results.json
```

Alternatively, build the standalone benchmark jar and pass JMH CLI flags directly:

```bash
./gradlew :ubenchmark:jmhJar
java -jar ubenchmark/build/libs/calcite-ubenchmark-*-jmh.jar ParserBenchmark -prof gc -rf json
```

## Recording results

When you have run the benchmarks, please record them in the relevant JIRA
case and link them here:

* ParserBenchmark:
  [459](https://issues.apache.org/jira/browse/CALCITE-459),
  [1012](https://issues.apache.org/jira/browse/CALCITE-1012)
* DefaultDirectedGraphBenchmark:
  [3827](https://issues.apache.org/jira/browse/CALCITE-3827)
* RelNodeConversionBenchmark:
  [4994](https://issues.apache.org/jira/browse/CALCITE-4994)
