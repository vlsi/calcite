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
plugins {
    id("me.champeau.jmh")
}

dependencies {
    jmhImplementation(platform(project(":bom")))
    jmhImplementation(project(":babel"))
    jmhImplementation(project(":core"))
    jmhImplementation(project(":linq4j"))
    jmhImplementation("com.google.guava:guava")
    jmhImplementation("org.codehaus.janino:commons-compiler")
    jmhImplementation("org.jspecify:jspecify")
    jmhImplementation("org.openjdk.jmh:jmh-core")
    jmhImplementation("org.openjdk.jmh:jmh-generator-annprocess")
    jmhImplementation(project(":testkit"))
    jmhImplementation("org.hsqldb:hsqldb::jdk8")
}

fun jmhProp(name: String): String? =
    providers.gradleProperty("jmh.$name").orNull?.trim()?.takeIf { it.isNotEmpty() }

fun jmhListProp(name: String): List<String>? =
    jmhProp(name)?.split(",")?.map { it.trim() }?.filter { it.isNotEmpty() }
        ?.takeIf { it.isNotEmpty() }

fun jmhSpaceListProp(name: String): List<String>? =
    jmhProp(name)?.split(Regex("\\s+"))?.filter { it.isNotEmpty() }
        ?.takeIf { it.isNotEmpty() }

jmh {
    jmhVersion.set(libs.versions.jmh)
    failOnError.set(jmhProp("failOnError")?.toBooleanStrict() ?: true)
    jmhListProp("includes")?.let { includes.set(it) }
    jmhListProp("excludes")?.let { excludes.set(it) }
    jmhListProp("profilers")?.let { profilers.set(it) }
    jmhListProp("benchmarkMode")?.let { benchmarkMode.set(it) }
    jmhProp("resultFormat")?.let { resultFormat.set(it) }
    jmhProp("resultsFile")?.let { resultsFile.set(file(it)) }
    (jmhProp("forks") ?: jmhProp("fork"))?.let { fork.set(it.toInt()) }
    jmhProp("warmupForks")?.let { warmupForks.set(it.toInt()) }
    jmhProp("warmupIterations")?.let { warmupIterations.set(it.toInt()) }
    jmhProp("iterations")?.let { iterations.set(it.toInt()) }
    jmhProp("warmup")?.let { warmup.set(it) }
    jmhProp("timeOnIteration")?.let { timeOnIteration.set(it) }
    jmhProp("timeUnit")?.let { timeUnit.set(it) }
    jmhProp("threads")?.let { threads.set(it.toInt()) }
    jmhProp("forceGC")?.let { forceGC.set(it.toBooleanStrict()) }
    jmhProp("verbosity")?.let { verbosity.set(it) }
    jmhSpaceListProp("jvmArgs")?.let { jvmArgs.set(it) }
    jmhSpaceListProp("jvmArgsAppend")?.let { jvmArgsAppend.set(it) }
    jmhSpaceListProp("jvmArgsPrepend")?.let { jvmArgsPrepend.set(it) }
    jmhProp("params")?.let { raw ->
        raw.split(";").map { it.trim() }.filter { it.isNotEmpty() }.forEach { entry ->
            val idx = entry.indexOf('=')
            require(idx > 0 && idx < entry.lastIndex) {
                "Invalid jmh.params entry '$entry'; expected 'key=v1,v2' separated by ';'"
            }
            val key = entry.substring(0, idx).trim()
            val values = entry.substring(idx + 1).split(",")
                .map { it.trim() }
                .filter { it.isNotEmpty() }
            benchmarkParameters.put(key, objects.listProperty(String::class.java).value(values))
        }
    }
}

val jmhSuiteTaskNames = setOf("jmhSmoke", "jmhPr", "jmhWeekly")

fun registerJmhSuite(
    name: String,
    suiteDescription: String,
    includes: List<String> = emptyList(),
    jmhArgs: List<String>,
    params: Map<String, String> = emptyMap(),
    resultsFilePath: String? = null,
    runnerJvmArgs: List<String> = emptyList()
) = tasks.register<JavaExec>(name) {
    group = "jmh"
    description = suiteDescription
    mainClass.set("org.openjdk.jmh.Main")
    classpath(tasks.named("jmhJar"))
    outputs.upToDateWhen { false }
    if (runnerJvmArgs.isNotEmpty()) {
        jvmArgs(runnerJvmArgs)
    }

    val allArgs = mutableListOf<String>()
    allArgs.addAll(jmhArgs)
    for ((key, value) in params) {
        allArgs.add("-p")
        allArgs.add("$key=$value")
    }
    if (resultsFilePath != null) {
        val outFile = layout.buildDirectory.file(resultsFilePath)
        outputs.file(outFile)
        allArgs.add("-rf")
        allArgs.add("json")
        allArgs.add("-rff")
        allArgs.add(outFile.get().asFile.absolutePath)
        doFirst {
            outFile.get().asFile.parentFile.mkdirs()
        }
    }
    allArgs.addAll(includes)
    args(allArgs)
}

registerJmhSuite(
    name = "jmhSmoke",
    suiteDescription = "Runs a fast single-shot smoke check across all Calcite JMH benchmarks.",
    jmhArgs = listOf("-bm", "ss", "-f", "0", "-wi", "0", "-i", "1", "-foe", "true"),
    params = mapOf(
        "unionNum" to "10",
        "matchOrder" to "ARBITRARY",
        "setOp" to "UNION",
        "nodeCount" to "100",
        "smallNodeCount" to "10",
        "duplicatePercent" to "50",
        "topN" to "50",
        "queries" to "1",
        "joins" to "1",
        "whereClauseDisjunctions" to "1",
        "query" to "FILTER_PROJECT",
        "ruleCollections" to "1",
        "rulesPerCollection" to "1",
        "firingPercent" to "50",
        "length" to "100",
        "comments" to "true",
        "columnLength" to "10",
        "stackDepth" to "0",
        "parser" to "core,babel",
        "mode" to "JANINO_WARM,JANINO_FRESH,PROXYING_REUSED_MQ,PROXYING_FRESH",
        "removePercent" to "50",
        "rowCount" to "10"
    ),
    runnerJvmArgs = listOf(
        "-Xmx2g",
        "-Xss8m",
        "-Dcalcite.disable.generate.rel.data.type.digest.string=true",
        "-Djmh.ignoreLock=true"
    )
)

registerJmhSuite(
    name = "jmhPr",
    suiteDescription = "Runs the curated PR baseline JMH benchmark suite with GC profiling and JSON output.",
    includes = listOf(
        "ParserBenchmark\\.(parseCached|parseNonCached)",
        "ParserInstantiationBenchmark\\.instantiateParser",
        "RelNodeConversionBenchmark\\.convertToRel",
        "HepQueryVarietyBenchmark\\.plan",
        "LargePlanBenchmark\\.testLargeUnionPlan",
        "MetadataBenchmark\\.(getRowCount|getPredicates|getUniqueKeys|getColumnOrigins|getSelectivity)",
        "SetOpDigestBenchmark\\.dedupOnInsert$",
        "TypeDigestBenchmark\\.testEquals$",
        "CodeGenerationBenchmark\\.(implementRoot|getBindableCacheHit)",
        "StatementTest\\.(prepareBindExecute|bindExecute)",
        "DefaultDirectedGraphBenchmark\\.(getInwardEdgesBenchmark|removeAllVertices)"
    ),
    jmhArgs = listOf(
        "-f", "1",
        "-wi", "3", "-w", "1s",
        "-i", "5", "-r", "1s",
        "-foe", "true",
        "-prof", "gc"
    ),
    params = mapOf(
        "length" to "1000",
        "comments" to "true",
        "stackDepth" to "0",
        "parser" to "core,babel",
        "columnLength" to "100",
        "query" to "FILTER_PROJECT,JOIN5,MIXED_DEEP",
        "ruleCollections" to "5",
        "rulesPerCollection" to "10",
        "firingPercent" to "50",
        "unionNum" to "100",
        "matchOrder" to "ARBITRARY",
        "setOp" to "UNION",
        "nodeCount" to "100",
        "duplicatePercent" to "50",
        "topN" to "500",
        "queries" to "10",
        "joins" to "1",
        "whereClauseDisjunctions" to "10",
        "mode" to "JANINO_FRESH",
        "removePercent" to "50",
        "rowCount" to "1000"
    ),
    resultsFilePath = "results/jmh/pr-results.json"
)

registerJmhSuite(
    name = "jmhWeekly",
    suiteDescription = "Runs the broader weekly JMH benchmark suite with GC profiling and JSON output.",
    jmhArgs = listOf(
        "-f", "2",
        "-wi", "3", "-w", "1s",
        "-i", "5", "-r", "1s",
        "-foe", "true",
        "-prof", "gc"
    ),
    params = mapOf(
        "length" to "1000",
        "comments" to "true",
        "stackDepth" to "0,100",
        "parser" to "core,babel",
        "columnLength" to "10,100",
        "query" to "FILTER_PROJECT,AGGREGATE,CORRELATED_EXISTS,JOIN5,MIXED_DEEP,UNION_WIDE,COMMON_SUBEXPR,UNION_PRUNE_EMPTY",
        "ruleCollections" to "1,5",
        "rulesPerCollection" to "10",
        "firingPercent" to "50",
        "unionNum" to "100,1000",
        "matchOrder" to "ARBITRARY",
        "setOp" to "UNION,INTERSECT",
        "nodeCount" to "100,1000",
        "smallNodeCount" to "10",
        "duplicatePercent" to "0,100",
        "topN" to "50,500,5000",
        "queries" to "1,10",
        "joins" to "1,10",
        "whereClauseDisjunctions" to "10",
        "mode" to "JANINO_WARM,JANINO_FRESH,PROXYING_REUSED_MQ,PROXYING_FRESH",
        "removePercent" to "10,50,100",
        "rowCount" to "10,1000"
    ),
    resultsFilePath = "results/jmh/weekly-results.json"
)

// See https://github.com/melix/jmh-gradle-plugin
// JMH options can be customized via Gradle properties (-Pjmh.includes=..., -Pjmh.profilers=..., etc.)
// or by building and executing the jar directly:
// ./gradlew :ubenchmark:jmhJar && java -jar ubenchmark/build/libs/calcite-ubenchmark-...-jmh.jar JMH_OPTIONS

tasks.matching { it.name == "jmhRunBytecodeGenerator" }.configureEach {
    mustRunAfter(tasks.matching { it.name == "processJmhJandexIndex" })
}

tasks.withType<JavaExec>().configureEach {
    if (name !in jmhSuiteTaskNames) {
        // Execution of .main methods from IDEA should re-generate benchmark classes if required
        dependsOn("jmhCompileGeneratedClasses")
        doFirst {
            // At best jmh plugin should add the generated directories to the Gradle model, however,
            // currently it builds the jar only :-/
            // IntelliJ IDEA "execute main method" adds a JavaExec task, so we configure it
            classpath(File(layout.buildDirectory.asFile.get(), "jmh-generated-classes"))
            classpath(File(layout.buildDirectory.asFile.get(), "jmh-generated-resources"))
        }
    }
}
