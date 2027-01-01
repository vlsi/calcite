// Licensed to the Apache Software Foundation (ASF) under one or more
// contributor license agreements.  See the NOTICE file distributed with
// this work for additional information regarding copyright ownership.
// The ASF licenses this file to you under the Apache License, Version 2.0
// (the "License"); you may not use this file except in compliance with
// the License.  You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import {
  compareJmhResults,
  escapeMd,
  formatMarkdownReport,
  formatSummaryMarkdown,
  parseCliArgs,
  summarizeJmhResults,
} from './compare-jmh.mjs';

const SCRIPT_PATH = fileURLToPath(new URL('./compare-jmh.mjs', import.meta.url));

function makeEntry({
  benchmark = 'org.apache.calcite.benchmarks.SampleBenchmark.run',
  mode = 'avgt',
  params = undefined,
  score = 100,
  scoreError = 2,
  scoreUnit = 'us/op',
  alloc = undefined,
  allocKey = '\u00b7gc.alloc.rate.norm',
} = {}) {
  const entry = {
    benchmark,
    mode,
    primaryMetric: {
      score,
      scoreError,
      scoreUnit,
    },
  };
  if (params !== undefined) {
    entry.params = params;
  }
  if (alloc !== undefined) {
    entry.secondaryMetrics = {
      [allocKey]: {
        score: alloc,
        scoreError: 1,
        scoreUnit: 'B/op',
      },
    };
  }
  return entry;
}

test('detects high-confidence allocation regression above 5% threshold', () => {
  const base = [makeEntry({ score: 100, scoreError: 5, alloc: 1000 })];
  const head = [makeEntry({ score: 101, scoreError: 5, alloc: 1120 })];

  const result = compareJmhResults(base, head);
  assert.equal(result.rows.length, 1);
  const row = result.rows[0];
  assert.equal(row.allocRegression, true);
  assert.equal(row.timeRegression, false);
  assert.equal(row.status, 'regression');
  assert.equal(row.confidence, 'high');
  assert.equal(result.summary.allocRegressions, 1);
  assert.equal(result.summary.totalRegressions, 1);
  assert.equal(result.summary.incomplete, false);
  assert.match(result.summary.verdict, /high-confidence allocation/);
});

test('supports unprefixed gc.alloc.rate.norm secondary metric key', () => {
  const base = [makeEntry({ alloc: 2000, allocKey: 'gc.alloc.rate.norm' })];
  const head = [makeEntry({ alloc: 2200, allocKey: 'gc.alloc.rate.norm' })];

  const result = compareJmhResults(base, head);
  assert.equal(result.rows[0].hasAlloc, true);
  assert.equal(result.rows[0].allocRegression, true);
  assert.equal(Math.round(result.rows[0].allocPctChange), 10);
});

test('ignores tiny absolute allocation delta below 64 B/op', () => {
  // +50% relative increase, but only +16 B/op absolute delta (< 64 B/op)
  const base = [makeEntry({ score: 50, scoreError: 2, alloc: 32 })];
  const head = [makeEntry({ score: 50, scoreError: 2, alloc: 48 })];

  const result = compareJmhResults(base, head);
  const row = result.rows[0];
  assert.equal(row.allocRegression, false);
  assert.equal(row.status, 'unchanged');
  assert.equal(result.summary.allocRegressions, 0);
  assert.equal(result.summary.totalRegressions, 0);
  assert.equal(result.summary.incomplete, false);
});

test('flags wall-clock regression only when 99.9% CIs do not overlap', () => {
  const base = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.Bench.nonOverlapping',
      score: 100,
      scoreError: 3,
      alloc: 1000,
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.Bench.overlapping',
      score: 100,
      scoreError: 20,
      alloc: 1000,
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.Bench.singleForkNaN',
      score: 100,
      scoreError: 'NaN',
      alloc: 1000,
    }),
  ];
  const head = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.Bench.nonOverlapping',
      score: 120,
      scoreError: 3,
      alloc: 1000,
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.Bench.overlapping',
      score: 120,
      scoreError: 20,
      alloc: 1000,
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.Bench.singleForkNaN',
      score: 118,
      scoreError: 'NaN',
      alloc: 1000,
    }),
  ];

  const result = compareJmhResults(base, head);
  const byName = new Map(result.rows.map(r => [r.shortName, r]));

  const nonOver = byName.get('Bench.nonOverlapping');
  assert.equal(nonOver.ciKnown, true);
  assert.equal(nonOver.ciNonOverlapping, true);
  assert.equal(nonOver.timeRegression, true);
  assert.equal(nonOver.status, 'regression');
  assert.equal(nonOver.confidence, 'medium');

  const over = byName.get('Bench.overlapping');
  assert.equal(over.ciKnown, true);
  assert.equal(over.ciNonOverlapping, false);
  assert.equal(over.timeRegression, false);
  assert.equal(over.status, 'unchanged');

  const nanCi = byName.get('Bench.singleForkNaN');
  assert.equal(nanCi.ciKnown, false);
  assert.equal(nanCi.timeRegression, true);
  assert.equal(nanCi.status, 'regression');
});

test('respects mode directionality for thrpt vs avgt', () => {
  const base = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.ModeBench.thrptRegress',
      mode: 'thrpt',
      score: 1000,
      scoreError: 10,
      scoreUnit: 'ops/s',
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.ModeBench.thrptImprove',
      mode: 'thrpt',
      score: 1000,
      scoreError: 10,
      scoreUnit: 'ops/s',
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.ModeBench.avgtImprove',
      mode: 'avgt',
      score: 100,
      scoreError: 2,
      scoreUnit: 'us/op',
    }),
  ];
  const head = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.ModeBench.thrptRegress',
      mode: 'thrpt',
      score: 800,
      scoreError: 10,
      scoreUnit: 'ops/s',
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.ModeBench.thrptImprove',
      mode: 'thrpt',
      score: 1250,
      scoreError: 10,
      scoreUnit: 'ops/s',
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.ModeBench.avgtImprove',
      mode: 'avgt',
      score: 75,
      scoreError: 2,
      scoreUnit: 'us/op',
    }),
  ];

  const result = compareJmhResults(base, head);
  const byName = new Map(result.rows.map(r => [r.shortName, r]));

  assert.equal(byName.get('ModeBench.thrptRegress').timeRegression, true);
  assert.equal(byName.get('ModeBench.thrptRegress').status, 'regression');

  assert.equal(byName.get('ModeBench.thrptImprove').timeRegression, false);
  assert.equal(byName.get('ModeBench.thrptImprove').timeImprovement, true);
  assert.equal(byName.get('ModeBench.thrptImprove').status, 'improvement');

  assert.equal(byName.get('ModeBench.avgtImprove').timeRegression, false);
  assert.equal(byName.get('ModeBench.avgtImprove').timeImprovement, true);
  assert.equal(byName.get('ModeBench.avgtImprove').status, 'improvement');
});

test('matches parameterized benchmarks regardless of key order and flags removed benchmark as incomplete', () => {
  const base = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.ParserBenchmark.parseCached',
      params: { length: '1000', comments: 'true' },
      score: 50,
      scoreError: 1,
      alloc: 4096,
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.OldBenchmark.removedCase',
      params: { size: '10' },
      score: 20,
      scoreError: 1,
    }),
  ];
  const head = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.ParserBenchmark.parseCached',
      params: { comments: 'true', length: '1000' },
      score: 40,
      scoreError: 1,
      alloc: 3000,
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.NewBenchmark.addedCase',
      params: { size: '50' },
      score: 30,
      scoreError: 1,
      alloc: 512,
    }),
  ];

  const result = compareJmhResults(base, head);
  assert.equal(result.rows.length, 1);
  assert.equal(result.rows[0].params, 'comments=true, length=1000');
  assert.equal(result.rows[0].status, 'improvement');
  assert.equal(result.added.length, 1);
  assert.equal(result.added[0].shortName, 'NewBenchmark.addedCase');
  assert.equal(result.removed.length, 1);
  assert.equal(result.removed[0].shortName, 'OldBenchmark.removedCase');
  assert.equal(result.summary.incomplete, true);
  assert.equal(result.summary.status, 'incomplete');

  const md = formatMarkdownReport(result, { baseRef: 'abc1234', headRef: 'def5678' });
  assert.match(md, /## JMH Benchmark Comparison/);
  assert.match(md, /⚠️ Incomplete comparison/);
  assert.match(md, /1 missing from head/);
  assert.doesNotMatch(md, /✅/);
  assert.match(md, /`ParserBenchmark\.parseCached`/);
  assert.match(md, /comments=true, length=1000/);
  assert.match(md, /### Added Benchmarks \(1\)/);
  assert.match(md, /`NewBenchmark\.addedCase`/);
  assert.match(md, /### Removed Benchmarks \(1\)/);
  assert.match(md, /`OldBenchmark\.removedCase`/);
});

test('reports incomplete comparison for empty or null inputs', () => {
  for (const [base, head] of [
    [[], []],
    [null, []],
    [[], [makeEntry()]],
    [[makeEntry()], null],
  ]) {
    const result = compareJmhResults(base, head);
    assert.equal(result.summary.incomplete, true);
    assert.equal(result.summary.status, 'incomplete');
    const md = formatMarkdownReport(result);
    assert.match(md, /⚠️ Incomplete comparison/);
    assert.doesNotMatch(md, /No significant changes detected/);
    assert.doesNotMatch(md, /✅/);
  }
});

test('flags non-finite head score as incomparable and incomplete', () => {
  const base = [makeEntry({ score: 100, scoreError: 2, alloc: 1000 })];
  const head = [makeEntry({ score: 'NaN', scoreError: 'NaN', alloc: 1000 })];

  const result = compareJmhResults(base, head);
  assert.equal(result.rows.length, 1);
  assert.equal(result.rows[0].incomparable, true);
  assert.equal(result.rows[0].invalidScore, true);
  assert.equal(result.rows[0].status, 'incomparable');
  assert.equal(result.summary.incomplete, true);
  assert.equal(result.summary.invalidScores, 1);

  const md = formatMarkdownReport(result);
  assert.match(md, /⚠️ Incomplete comparison/);
  assert.match(md, /non-finite primary score/);
  assert.doesNotMatch(md, /✅/);
});

test('distinguishes multi-mode benchmarks with identical name and params', () => {
  const base = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.DualBench.work',
      mode: 'avgt',
      params: { size: '100' },
      score: 50,
      scoreError: 1,
      scoreUnit: 'us/op',
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.DualBench.work',
      mode: 'thrpt',
      params: { size: '100' },
      score: 20000,
      scoreError: 100,
      scoreUnit: 'ops/s',
    }),
  ];
  const head = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.DualBench.work',
      mode: 'avgt',
      params: { size: '100' },
      score: 50,
      scoreError: 1,
      scoreUnit: 'us/op',
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.DualBench.work',
      mode: 'thrpt',
      params: { size: '100' },
      score: 15000,
      scoreError: 100,
      scoreUnit: 'ops/s',
    }),
  ];

  const result = compareJmhResults(base, head);
  assert.equal(result.rows.length, 2);
  const byMode = new Map(result.rows.map(r => [r.mode, r]));
  assert.equal(byMode.get('avgt').status, 'unchanged');
  assert.equal(byMode.get('thrpt').status, 'regression');
  assert.equal(result.summary.timeRegressions, 1);
});

test('marks unit mismatch and mode mismatch as incomparable without bogus deltas', () => {
  const base = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.MismatchBench.unitChanged',
      mode: 'avgt',
      score: 500,
      scoreError: 5,
      scoreUnit: 'us/op',
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.MismatchBench.modeChanged',
      mode: 'avgt',
      score: 50,
      scoreError: 1,
      scoreUnit: 'us/op',
    }),
  ];
  const head = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.MismatchBench.unitChanged',
      mode: 'avgt',
      score: 0.5,
      scoreError: 0.01,
      scoreUnit: 'ms/op',
    }),
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.MismatchBench.modeChanged',
      mode: 'thrpt',
      score: 20000,
      scoreError: 100,
      scoreUnit: 'ops/s',
    }),
  ];

  const result = compareJmhResults(base, head);
  assert.equal(result.rows.length, 2);
  assert.equal(result.added.length, 0);
  assert.equal(result.removed.length, 0);
  assert.equal(result.summary.incomparable, 2);
  assert.equal(result.summary.totalRegressions, 0);
  assert.equal(result.summary.incomplete, true);

  const byName = new Map(result.rows.map(r => [r.shortName, r]));
  assert.match(byName.get('MismatchBench.unitChanged').incomparableReason, /unit mismatch/);
  assert.ok(Number.isNaN(byName.get('MismatchBench.unitChanged').scorePctChange));
  assert.match(byName.get('MismatchBench.modeChanged').incomparableReason, /mode mismatch/);
  assert.ok(Number.isNaN(byName.get('MismatchBench.modeChanged').scorePctChange));

  const md = formatMarkdownReport(result);
  assert.match(md, /⚠️ Incomplete comparison/);
  assert.match(md, /Incomparable \(unit mismatch/);
  assert.match(md, /Incomparable \(mode mismatch/);
});

test('escapes markdown special characters in table cells', () => {
  assert.equal(escapeMd('a|b<c>`d`\ne'), 'a\\|b&lt;c&gt;\\`d\\` e');

  const base = [makeEntry({ params: { expr: 'a|b<c>`x`' }, score: 10, scoreError: 1 })];
  const head = [makeEntry({ params: { expr: 'a|b<c>`x`' }, score: 10, scoreError: 1 })];
  const md = formatMarkdownReport(compareJmhResults(base, head));
  assert.match(md, /expr=a\\\|b&lt;c&gt;\\`x\\`/);
});

test('validates numeric CLI arguments and rejects invalid thresholds', () => {
  assert.throws(() => parseCliArgs(['a.json', 'b.json', '--alloc-threshold']), /Missing value/);
  assert.throws(() => parseCliArgs(['a.json', 'b.json', '--alloc-threshold', 'abc']), /Invalid value/);
  assert.throws(() => parseCliArgs(['a.json', 'b.json', '--time-threshold', '-5']), /Invalid value/);
  assert.throws(() => parseCliArgs(['a.json', 'b.json', '--alloc-min-bytes', 'NaN']), /Invalid value/);

  const res = spawnSync(process.execPath, [SCRIPT_PATH, 'a.json', 'b.json', '--alloc-threshold', 'notanumber'], {
    encoding: 'utf8',
  });
  assert.notEqual(res.status, 0);
  assert.match(res.stderr, /Invalid value for --alloc-threshold/);
});

test('formats single-file weekly summary markdown', () => {
  const entries = [
    makeEntry({
      benchmark: 'org.apache.calcite.benchmarks.LargePlanBenchmark.testLargeUnionPlan',
      params: { unionNum: '100', setOp: 'UNION' },
      score: 12.5,
      scoreError: 0.4,
      scoreUnit: 'ms/op',
      alloc: 204800,
    }),
  ];
  const summary = summarizeJmhResults(entries);
  assert.equal(summary.total, 1);
  const md = formatSummaryMarkdown(summary, { title: 'Weekly JMH Benchmarks' });
  assert.match(md, /## Weekly JMH Benchmarks/);
  assert.match(md, /`LargePlanBenchmark\.testLargeUnionPlan`/);
  assert.match(md, /setOp=UNION, unionNum=100/);
  assert.match(md, /204,800/);
});
