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

// Zero-dependency JMH JSON comparison and summary tool (Node 20+ ESM).
//
// Usage:
//   node .github/scripts/compare-jmh.mjs <base.json> <head.json> \
//     [--alloc-threshold 5] [--time-threshold 10] [--alloc-min-bytes 64] \
//     [--markdown-out <file>] [--fail-on-regression] [--fail-on-incomplete]
//
//   node .github/scripts/compare-jmh.mjs --summary <results.json> \
//     [--markdown-out <file>]

import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const DEFAULT_ALLOC_THRESHOLD = 5;
export const DEFAULT_TIME_THRESHOLD = 10;
export const DEFAULT_ALLOC_MIN_BYTES = 64;

/**
 * Safely parses a JMH numeric field, returning NaN for null, undefined, "NaN",
 * or non-finite values.
 */
export function toFiniteNumber(value) {
  if (value === null || value === undefined || value === '' || value === 'NaN') {
    return Number.NaN;
  }
  const num = Number(value);
  return Number.isFinite(num) ? num : Number.NaN;
}

/**
 * Formats benchmark parameters canonically with sorted keys so matching is
 * independent of JSON property order.
 */
export function formatParams(params) {
  if (!params || typeof params !== 'object') {
    return '';
  }
  const keys = Object.keys(params).sort();
  if (keys.length === 0) {
    return '';
  }
  return keys.map(k => `${k}=${params[k]}`).join(', ');
}

/**
 * Builds the canonical matching key for a JMH benchmark entry:
 * benchmark FQN + mode + sorted params (so multi-mode runs do not collide).
 */
export function benchmarkKey(entry) {
  const name = entry?.benchmark ?? '';
  const mode = String(entry?.mode ?? '').toLowerCase();
  const params = formatParams(entry?.params);
  return `${name}|${mode}|${params}`;
}

function benchmarkNameParamsKey(entry) {
  const name = entry?.benchmark ?? '';
  const params = formatParams(entry?.params);
  return `${name}|${params}`;
}

/**
 * Shortens a fully qualified benchmark name to ClassName.methodName.
 */
export function shortBenchmarkName(fqn) {
  if (!fqn) {
    return '';
  }
  const parts = String(fqn).split('.');
  if (parts.length <= 2) {
    return fqn;
  }
  return `${parts[parts.length - 2]}.${parts[parts.length - 1]}`;
}

/**
 * Extracts the gc.alloc.rate.norm secondary metric from a JMH result entry.
 * Handles both JMH's middle-dot prefixed key ("·gc.alloc.rate.norm") and
 * unprefixed "gc.alloc.rate.norm".
 */
export function findAllocNormMetric(entry) {
  const secondary = entry?.secondaryMetrics;
  if (!secondary || typeof secondary !== 'object') {
    return null;
  }
  if (secondary['gc.alloc.rate.norm']) {
    return secondary['gc.alloc.rate.norm'];
  }
  if (secondary['\u00b7gc.alloc.rate.norm']) {
    return secondary['\u00b7gc.alloc.rate.norm'];
  }
  for (const [key, metric] of Object.entries(secondary)) {
    const normalized = key.replace(/^[\u00b7.:]+/, '');
    if (normalized === 'gc.alloc.rate.norm') {
      return metric;
    }
  }
  return null;
}

/**
 * Returns true if higher primary score is better for the given JMH mode.
 * Throughput ("thrpt") is higher-is-better; "avgt", "sample", "ss" are
 * lower-is-better.
 */
export function isHigherBetter(mode) {
  return String(mode || '').toLowerCase() === 'thrpt';
}

/**
 * Computes percentage change from base to head: ((head - base) / |base|) * 100.
 */
export function percentChange(base, head) {
  if (!Number.isFinite(base) || !Number.isFinite(head)) {
    return Number.NaN;
  }
  if (base === 0) {
    if (head === 0) {
      return 0;
    }
    return head > 0 ? Number.POSITIVE_INFINITY : Number.NEGATIVE_INFINITY;
  }
  return ((head - base) / Math.abs(base)) * 100;
}

/**
 * Checks whether two 99.9% confidence intervals [score - err, score + err] are
 * disjoint. When either error is NaN/non-finite (e.g. single-fork runs),
 * returns { known: false, nonOverlapping: false }.
 */
export function checkConfidenceIntervals(baseScore, baseError, headScore, headError) {
  if (
    !Number.isFinite(baseScore) ||
    !Number.isFinite(headScore) ||
    !Number.isFinite(baseError) ||
    !Number.isFinite(headError) ||
    baseError < 0 ||
    headError < 0
  ) {
    return { known: false, nonOverlapping: false };
  }
  const baseLo = baseScore - baseError;
  const baseHi = baseScore + baseError;
  const headLo = headScore - headError;
  const headHi = headScore + headError;
  const nonOverlapping = headLo > baseHi || baseLo > headHi;
  return { known: true, nonOverlapping };
}

function buildIncomparableRow(key, baseEntry, headEntry, reason) {
  const baseMode = String(baseEntry?.mode ?? '').toLowerCase();
  const headMode = String(headEntry?.mode ?? '').toLowerCase();
  const baseScore = toFiniteNumber(baseEntry?.primaryMetric?.score);
  const baseError = toFiniteNumber(baseEntry?.primaryMetric?.scoreError);
  const headScore = toFiniteNumber(headEntry?.primaryMetric?.score);
  const headError = toFiniteNumber(headEntry?.primaryMetric?.scoreError);
  const baseUnit = baseEntry?.primaryMetric?.scoreUnit || '';
  const headUnit = headEntry?.primaryMetric?.scoreUnit || '';
  const baseAllocMetric = findAllocNormMetric(baseEntry);
  const headAllocMetric = findAllocNormMetric(headEntry);
  const baseAlloc = toFiniteNumber(baseAllocMetric?.score);
  const headAlloc = toFiniteNumber(headAllocMetric?.score);

  return {
    key,
    benchmark: headEntry?.benchmark ?? baseEntry?.benchmark ?? '',
    shortName: shortBenchmarkName(headEntry?.benchmark ?? baseEntry?.benchmark ?? ''),
    params: formatParams(headEntry?.params ?? baseEntry?.params),
    mode: headMode || baseMode || 'unknown',
    baseMode,
    headMode,
    higherBetter: isHigherBetter(headMode || baseMode),
    scoreUnit: headUnit || baseUnit,
    baseScoreUnit: baseUnit,
    headScoreUnit: headUnit,
    baseScore,
    baseError,
    headScore,
    headError,
    scorePctChange: Number.NaN,
    scoreDegradationPct: Number.NaN,
    ciKnown: false,
    ciNonOverlapping: false,
    hasAlloc: false,
    allocUnit: headAllocMetric?.scoreUnit || baseAllocMetric?.scoreUnit || 'B/op',
    baseAlloc,
    headAlloc,
    allocDelta: Number.NaN,
    allocPctChange: Number.NaN,
    allocRegression: false,
    timeRegression: false,
    allocImprovement: false,
    timeImprovement: false,
    incomparable: true,
    incomparableReason: reason,
    invalidScore: !Number.isFinite(baseScore) || !Number.isFinite(headScore),
    status: 'incomparable',
    confidence: 'none',
    reasons: [reason],
  };
}

/**
 * Compares two JMH JSON result arrays and classifies regressions, improvements,
 * unchanged benchmarks, incomparable/invalid rows, and added/removed benchmarks.
 */
export function compareJmhResults(baseResults, headResults, options = {}) {
  const allocThreshold = options.allocThreshold ?? DEFAULT_ALLOC_THRESHOLD;
  const timeThreshold = options.timeThreshold ?? DEFAULT_TIME_THRESHOLD;
  const allocMinBytes = options.allocMinBytes ?? DEFAULT_ALLOC_MIN_BYTES;

  const baseValid = Array.isArray(baseResults);
  const headValid = Array.isArray(headResults);
  const baseList = baseValid ? baseResults : [];
  const headList = headValid ? headResults : [];

  const baseMap = new Map();
  for (const entry of baseList) {
    baseMap.set(benchmarkKey(entry), entry);
  }

  const headMap = new Map();
  for (const entry of headList) {
    headMap.set(benchmarkKey(entry), entry);
  }

  const rows = [];
  const unmatchedHead = [];
  const unmatchedBase = [];

  for (const [key, headEntry] of headMap.entries()) {
    const baseEntry = baseMap.get(key);
    if (!baseEntry) {
      unmatchedHead.push(headEntry);
      continue;
    }

    const baseMode = String(baseEntry.mode ?? '').toLowerCase();
    const headMode = String(headEntry.mode ?? '').toLowerCase();
    const baseUnit = baseEntry.primaryMetric?.scoreUnit || '';
    const headUnit = headEntry.primaryMetric?.scoreUnit || '';

    if (baseMode && headMode && baseMode !== headMode) {
      rows.push(
        buildIncomparableRow(
          key,
          baseEntry,
          headEntry,
          `mode mismatch (${baseMode} vs ${headMode})`
        )
      );
      continue;
    }

    if (baseUnit && headUnit && baseUnit !== headUnit) {
      rows.push(
        buildIncomparableRow(
          key,
          baseEntry,
          headEntry,
          `unit mismatch (${baseUnit} vs ${headUnit})`
        )
      );
      continue;
    }

    const mode = headMode || baseMode || 'avgt';
    const higherBetter = isHigherBetter(mode);

    const baseScore = toFiniteNumber(baseEntry.primaryMetric?.score);
    const baseError = toFiniteNumber(baseEntry.primaryMetric?.scoreError);
    const headScore = toFiniteNumber(headEntry.primaryMetric?.score);
    const headError = toFiniteNumber(headEntry.primaryMetric?.scoreError);
    const scoreUnit = headUnit || baseUnit;

    if (!Number.isFinite(baseScore) || !Number.isFinite(headScore)) {
      rows.push(
        buildIncomparableRow(
          key,
          baseEntry,
          headEntry,
          'non-finite primary score'
        )
      );
      continue;
    }

    const scorePctChange = percentChange(baseScore, headScore);
    // Positive degradationPct always means worse performance.
    const scoreDegradationPct = higherBetter ? -scorePctChange : scorePctChange;
    const ci = checkConfidenceIntervals(baseScore, baseError, headScore, headError);
    const ciAllowsFlag = ci.known ? ci.nonOverlapping : true;

    const timeRegression =
      Number.isFinite(scoreDegradationPct) &&
      scoreDegradationPct > timeThreshold &&
      ciAllowsFlag;
    const timeImprovement =
      Number.isFinite(scoreDegradationPct) &&
      scoreDegradationPct < -timeThreshold &&
      ciAllowsFlag;

    const baseAllocMetric = findAllocNormMetric(baseEntry);
    const headAllocMetric = findAllocNormMetric(headEntry);
    const baseAlloc = toFiniteNumber(baseAllocMetric?.score);
    const headAlloc = toFiniteNumber(headAllocMetric?.score);
    const allocUnit = headAllocMetric?.scoreUnit || baseAllocMetric?.scoreUnit || 'B/op';
    const hasAlloc = Number.isFinite(baseAlloc) && Number.isFinite(headAlloc);

    const allocDelta = hasAlloc ? headAlloc - baseAlloc : Number.NaN;
    const allocPctChange = hasAlloc ? percentChange(baseAlloc, headAlloc) : Number.NaN;

    const allocRegression =
      hasAlloc &&
      allocPctChange > allocThreshold &&
      allocDelta >= allocMinBytes;
    const allocImprovement =
      hasAlloc &&
      allocPctChange < -allocThreshold &&
      -allocDelta >= allocMinBytes;

    let status = 'unchanged';
    let confidence = 'none';
    const reasons = [];
    if (allocRegression) {
      reasons.push('alloc');
    }
    if (timeRegression) {
      reasons.push('time');
    }
    if (reasons.length > 0) {
      status = 'regression';
      confidence = allocRegression ? 'high' : 'medium';
    } else if (allocImprovement || timeImprovement) {
      status = 'improvement';
      confidence = allocImprovement ? 'high' : 'medium';
      if (allocImprovement) {
        reasons.push('alloc');
      }
      if (timeImprovement) {
        reasons.push('time');
      }
    }

    rows.push({
      key,
      benchmark: headEntry.benchmark,
      shortName: shortBenchmarkName(headEntry.benchmark),
      params: formatParams(headEntry.params),
      mode,
      baseMode,
      headMode,
      higherBetter,
      scoreUnit,
      baseScoreUnit: baseUnit,
      headScoreUnit: headUnit,
      baseScore,
      baseError,
      headScore,
      headError,
      scorePctChange,
      scoreDegradationPct,
      ciKnown: ci.known,
      ciNonOverlapping: ci.nonOverlapping,
      hasAlloc,
      allocUnit,
      baseAlloc,
      headAlloc,
      allocDelta,
      allocPctChange,
      allocRegression,
      timeRegression,
      allocImprovement,
      timeImprovement,
      incomparable: false,
      incomparableReason: null,
      invalidScore: false,
      status,
      confidence,
      reasons,
    });
  }

  for (const [key, baseEntry] of baseMap.entries()) {
    if (!headMap.has(key)) {
      unmatchedBase.push(baseEntry);
    }
  }

  // Detect benchmarks whose mode changed between base and head (same name+params
  // unmatched in both sets) so we report them explicitly as mode-mismatch rows
  // rather than silently treating them as unrelated added/removed entries.
  const unmatchedBaseByNameParams = new Map();
  for (const entry of unmatchedBase) {
    const npKey = benchmarkNameParamsKey(entry);
    const list = unmatchedBaseByNameParams.get(npKey) ?? [];
    list.push(entry);
    unmatchedBaseByNameParams.set(npKey, list);
  }
  const unmatchedHeadByNameParams = new Map();
  for (const entry of unmatchedHead) {
    const npKey = benchmarkNameParamsKey(entry);
    const list = unmatchedHeadByNameParams.get(npKey) ?? [];
    list.push(entry);
    unmatchedHeadByNameParams.set(npKey, list);
  }

  const matchedModeMismatchBase = new Set();
  const matchedModeMismatchHead = new Set();
  for (const [npKey, baseEntries] of unmatchedBaseByNameParams.entries()) {
    const headEntries = unmatchedHeadByNameParams.get(npKey);
    if (baseEntries.length === 1 && headEntries && headEntries.length === 1) {
      const b = baseEntries[0];
      const h = headEntries[0];
      const bMode = String(b.mode ?? 'unknown').toLowerCase();
      const hMode = String(h.mode ?? 'unknown').toLowerCase();
      rows.push(
        buildIncomparableRow(
          `${npKey}|${bMode}->${hMode}`,
          b,
          h,
          `mode mismatch (${bMode} vs ${hMode})`
        )
      );
      matchedModeMismatchBase.add(b);
      matchedModeMismatchHead.add(h);
    }
  }

  const added = unmatchedHead
    .filter(e => !matchedModeMismatchHead.has(e))
    .map(extractSummaryRow);
  const removed = unmatchedBase
    .filter(e => !matchedModeMismatchBase.has(e))
    .map(extractSummaryRow);

  rows.sort((a, b) => a.key.localeCompare(b.key));
  added.sort((a, b) => a.key.localeCompare(b.key));
  removed.sort((a, b) => a.key.localeCompare(b.key));

  const allocRegressions = rows.filter(r => r.allocRegression).length;
  const timeRegressions = rows.filter(r => r.timeRegression).length;
  const totalRegressions = rows.filter(r => r.status === 'regression').length;
  const improvements = rows.filter(r => r.status === 'improvement').length;
  const unchanged = rows.filter(r => r.status === 'unchanged').length;
  const incomparable = rows.filter(r => r.incomparable).length;
  const invalidScores = rows.filter(r => r.invalidScore).length;
  const comparableCount = rows.length - incomparable;

  const incompleteReasons = [];
  if (!baseValid || !headValid) {
    incompleteReasons.push('invalid input JSON');
  }
  if (baseList.length === 0 || headList.length === 0) {
    incompleteReasons.push(
      baseList.length === 0 && headList.length === 0
        ? 'empty base and head results'
        : baseList.length === 0
          ? 'empty base results'
          : 'empty head results'
    );
  } else if (comparableCount === 0) {
    incompleteReasons.push('0 comparable benchmarks');
  }
  if (invalidScores > 0) {
    incompleteReasons.push(`${invalidScores} non-finite score${invalidScores === 1 ? '' : 's'}`);
  }
  const mismatchCount = incomparable - invalidScores;
  if (mismatchCount > 0) {
    incompleteReasons.push(`${mismatchCount} incomparable (mode/unit mismatch)`);
  }
  if (removed.length > 0) {
    incompleteReasons.push(`${removed.length} missing from head`);
  }

  const incomplete = incompleteReasons.length > 0;

  let verdict;
  let overallStatus;
  if (allocRegressions > 0) {
    overallStatus = 'regression';
    verdict = `Regressions detected (${allocRegressions} high-confidence allocation, ${timeRegressions} wall-clock)`;
    if (incomplete) {
      verdict += `; incomplete: ${incompleteReasons.join(', ')}`;
    }
  } else if (timeRegressions > 0) {
    overallStatus = 'regression';
    verdict = `Potential regressions detected (${timeRegressions} medium-confidence wall-clock)`;
    if (incomplete) {
      verdict += `; incomplete: ${incompleteReasons.join(', ')}`;
    }
  } else if (incomplete) {
    overallStatus = 'incomplete';
    verdict = `Incomplete comparison (${incompleteReasons.join(', ')})`;
  } else if (improvements > 0) {
    overallStatus = 'improvement';
    verdict = `No regressions detected (${improvements} improvement${improvements === 1 ? '' : 's'})`;
  } else {
    overallStatus = 'unchanged';
    verdict = 'No significant changes detected';
  }

  return {
    options: { allocThreshold, timeThreshold, allocMinBytes },
    rows,
    added,
    removed,
    summary: {
      total: rows.length,
      comparable: comparableCount,
      allocRegressions,
      timeRegressions,
      totalRegressions,
      improvements,
      unchanged,
      incomparable,
      invalidScores,
      added: added.length,
      removed: removed.length,
      incomplete,
      incompleteReasons,
      status: overallStatus,
      verdict,
    },
  };
}

function extractSummaryRow(entry) {
  const allocMetric = findAllocNormMetric(entry);
  return {
    key: benchmarkKey(entry),
    benchmark: entry?.benchmark ?? '',
    shortName: shortBenchmarkName(entry?.benchmark ?? ''),
    params: formatParams(entry?.params),
    mode: String(entry?.mode ?? 'avgt').toLowerCase(),
    score: toFiniteNumber(entry?.primaryMetric?.score),
    scoreError: toFiniteNumber(entry?.primaryMetric?.scoreError),
    scoreUnit: entry?.primaryMetric?.scoreUnit ?? '',
    alloc: toFiniteNumber(allocMetric?.score),
    allocUnit: allocMetric?.scoreUnit ?? 'B/op',
  };
}

/**
 * Summarizes a single JMH JSON result array (for weekly longitudinal reports).
 */
export function summarizeJmhResults(results) {
  const list = Array.isArray(results) ? results : [];
  const rows = list.map(extractSummaryRow);
  rows.sort((a, b) => a.key.localeCompare(b.key));
  return { rows, total: rows.length };
}

function formatNumber(num) {
  if (!Number.isFinite(num)) {
    return 'N/A';
  }
  const abs = Math.abs(num);
  if (abs === 0) {
    return '0';
  }
  if (abs >= 1000) {
    return num.toLocaleString('en-US', { maximumFractionDigits: 1 });
  }
  if (abs >= 10) {
    return num.toLocaleString('en-US', { maximumFractionDigits: 2 });
  }
  return num.toLocaleString('en-US', { maximumFractionDigits: 3 });
}

function formatScoreWithError(score, error, unit) {
  if (!Number.isFinite(score)) {
    return 'NaN';
  }
  const scoreStr = formatNumber(score);
  const errStr = Number.isFinite(error) ? ` ± ${formatNumber(error)}` : '';
  const unitStr = unit ? ` ${escapeMd(unit)}` : '';
  return `${scoreStr}${errStr}${unitStr}`;
}

function formatAlloc(alloc) {
  if (!Number.isFinite(alloc)) {
    return '—';
  }
  return Math.round(alloc).toLocaleString('en-US');
}

function formatPct(pct) {
  if (pct === Number.POSITIVE_INFINITY) {
    return '+∞%';
  }
  if (pct === Number.NEGATIVE_INFINITY) {
    return '-∞%';
  }
  if (!Number.isFinite(pct)) {
    return '—';
  }
  const sign = pct > 0 ? '+' : '';
  return `${sign}${pct.toFixed(1)}%`;
}

/**
 * Escapes Markdown table-breaking and HTML-sensitive characters for table cells.
 */
export function escapeMd(text) {
  return String(text ?? '')
    .replace(/\r?\n/g, ' ')
    .replace(/\|/g, '\\|')
    .replace(/`/g, '\\`')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;');
}

function formatCodeCell(text) {
  const sanitized = String(text ?? '')
    .replace(/\r?\n/g, ' ')
    .replace(/\|/g, '\\|');
  if (!sanitized.includes('`')) {
    return `\`${sanitized}\``;
  }
  return `\`\` ${sanitized.replace(/`/g, "'")} \`\``;
}

function formatRowStatus(row) {
  if (row.incomparable) {
    return `⚠️ Incomparable (${escapeMd(row.incomparableReason)})`;
  }
  if (row.allocRegression && row.timeRegression) {
    return '🔴 Alloc + Time regression';
  }
  if (row.allocRegression) {
    return '🔴 Alloc regression';
  }
  if (row.timeRegression) {
    return '🟠 Time regression';
  }
  if (row.allocImprovement && row.timeImprovement) {
    return '🟢 Alloc + Time improved';
  }
  if (row.allocImprovement) {
    return '🟢 Alloc improved';
  }
  if (row.timeImprovement) {
    return '🟢 Time improved';
  }
  return '⚪ —';
}

/**
 * Formats a comparison result from compareJmhResults() into compact
 * GitHub-Flavored Markdown suitable for PR comments and $GITHUB_STEP_SUMMARY.
 */
export function formatMarkdownReport(comparison, meta = {}) {
  const { options, rows, added, removed, summary } = comparison;
  const lines = [];

  lines.push('## JMH Benchmark Comparison');
  lines.push('');

  const icon =
    summary.allocRegressions > 0
      ? '🔴'
      : summary.timeRegressions > 0
        ? '🟠'
        : summary.incomplete
          ? '⚠️'
          : summary.improvements > 0
            ? '🟢'
            : '✅';

  lines.push(`**Verdict:** ${icon} ${escapeMd(summary.verdict)}`);
  lines.push('');

  const metaParts = [];
  if (meta.baseRef) {
    metaParts.push(`Base: ${formatCodeCell(meta.baseRef)}`);
  }
  if (meta.headRef) {
    metaParts.push(`Head: ${formatCodeCell(meta.headRef)}`);
  }
  metaParts.push(
    `Thresholds: alloc > +${options.allocThreshold}% (≥ ${options.allocMinBytes} B/op), ` +
    `time > ${options.timeThreshold}% (non-overlapping 99.9% CI)`
  );
  lines.push(metaParts.join(' · '));
  lines.push('');

  if (rows.length === 0) {
    lines.push('_No matching benchmarks found between base and head._');
  } else {
    lines.push('| Benchmark | Params | Base Score | Head Score | Score Δ | Base Alloc (B/op) | Head Alloc (B/op) | Alloc Δ | Status |');
    lines.push('| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |');

    for (const row of rows) {
      const scoreDelta = row.incomparable
        ? '—'
        : `${formatPct(row.scorePctChange)}${row.ciKnown ? (row.ciNonOverlapping ? ' *' : '') : ' †'}`;
      const allocDelta = !row.incomparable && row.hasAlloc ? formatPct(row.allocPctChange) : '—';
      const baseUnit = row.baseScoreUnit ?? row.scoreUnit;
      const headUnit = row.headScoreUnit ?? row.scoreUnit;
      lines.push(
        `| ${formatCodeCell(row.shortName)} ` +
        `| ${escapeMd(row.params || '—')} ` +
        `| ${formatScoreWithError(row.baseScore, row.baseError, baseUnit)} ` +
        `| ${formatScoreWithError(row.headScore, row.headError, headUnit)} ` +
        `| ${scoreDelta} ` +
        `| ${formatAlloc(row.baseAlloc)} ` +
        `| ${formatAlloc(row.headAlloc)} ` +
        `| ${allocDelta} ` +
        `| ${formatRowStatus(row)} |`
      );
    }
    lines.push('');
    lines.push(
      '_Legend: `*` non-overlapping 99.9% CIs; `†` single-fork / NaN CI error. ' +
      'Allocation (`gc.alloc.rate.norm`) is the primary low-noise regression signal on shared CI runners._'
    );
  }

  if (added.length > 0) {
    lines.push('');
    lines.push(`### Added Benchmarks (${added.length})`);
    lines.push('');
    lines.push('| Benchmark | Params | Score | Alloc (B/op) |');
    lines.push('| --- | --- | ---: | ---: |');
    for (const row of added) {
      lines.push(
        `| ${formatCodeCell(row.shortName)} ` +
        `| ${escapeMd(row.params || '—')} ` +
        `| ${formatScoreWithError(row.score, row.scoreError, row.scoreUnit)} ` +
        `| ${formatAlloc(row.alloc)} |`
      );
    }
  }

  if (removed.length > 0) {
    lines.push('');
    lines.push(`### Removed Benchmarks (${removed.length})`);
    lines.push('');
    lines.push('| Benchmark | Params | Base Score | Base Alloc (B/op) |');
    lines.push('| --- | --- | ---: | ---: |');
    for (const row of removed) {
      lines.push(
        `| ${formatCodeCell(row.shortName)} ` +
        `| ${escapeMd(row.params || '—')} ` +
        `| ${formatScoreWithError(row.score, row.scoreError, row.scoreUnit)} ` +
        `| ${formatAlloc(row.alloc)} |`
      );
    }
  }

  return `${lines.join('\n')}\n`;
}

/**
 * Formats a single JMH result file summary into GitHub-Flavored Markdown.
 */
export function formatSummaryMarkdown(summary, meta = {}) {
  const lines = [];
  lines.push(`## ${escapeMd(meta.title || 'JMH Benchmark Results')}`);
  lines.push('');
  lines.push(`Benchmarks recorded: **${summary.total}**`);
  lines.push('');

  if (summary.rows.length === 0) {
    lines.push('_No benchmark results found._');
  } else {
    lines.push('| Benchmark | Params | Mode | Score | Alloc (B/op) |');
    lines.push('| --- | --- | :---: | ---: | ---: |');
    for (const row of summary.rows) {
      lines.push(
        `| ${formatCodeCell(row.shortName)} ` +
        `| ${escapeMd(row.params || '—')} ` +
        `| ${escapeMd(row.mode)} ` +
        `| ${formatScoreWithError(row.score, row.scoreError, row.scoreUnit)} ` +
        `| ${formatAlloc(row.alloc)} |`
      );
    }
  }

  return `${lines.join('\n')}\n`;
}

function requireOptionValue(argv, index, flag) {
  if (index + 1 >= argv.length) {
    throw new Error(`Missing value for ${flag}`);
  }
  const value = argv[index + 1];
  if (value === undefined || value === '' || value.startsWith('--')) {
    throw new Error(`Missing value for ${flag}`);
  }
  return value;
}

function parseNonNegativeNumber(raw, flag) {
  const num = Number(raw);
  if (!Number.isFinite(num) || num < 0) {
    throw new Error(`Invalid value for ${flag}: "${raw}" (expected a non-negative finite number)`);
  }
  return num;
}

export function parseCliArgs(argv) {
  const positional = [];
  const opts = {
    allocThreshold: DEFAULT_ALLOC_THRESHOLD,
    timeThreshold: DEFAULT_TIME_THRESHOLD,
    allocMinBytes: DEFAULT_ALLOC_MIN_BYTES,
    markdownOut: null,
    summaryFile: null,
    baseRef: null,
    headRef: null,
    title: null,
    failOnRegression: false,
    failOnIncomplete: false,
  };

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--alloc-threshold') {
      const raw = requireOptionValue(argv, i, arg);
      opts.allocThreshold = parseNonNegativeNumber(raw, arg);
      i++;
    } else if (arg === '--time-threshold') {
      const raw = requireOptionValue(argv, i, arg);
      opts.timeThreshold = parseNonNegativeNumber(raw, arg);
      i++;
    } else if (arg === '--alloc-min-bytes') {
      const raw = requireOptionValue(argv, i, arg);
      opts.allocMinBytes = parseNonNegativeNumber(raw, arg);
      i++;
    } else if (arg === '--markdown-out') {
      opts.markdownOut = requireOptionValue(argv, i, arg);
      i++;
    } else if (arg === '--summary') {
      opts.summaryFile = requireOptionValue(argv, i, arg);
      i++;
    } else if (arg === '--base-ref') {
      opts.baseRef = requireOptionValue(argv, i, arg);
      i++;
    } else if (arg === '--head-ref') {
      opts.headRef = requireOptionValue(argv, i, arg);
      i++;
    } else if (arg === '--title') {
      opts.title = requireOptionValue(argv, i, arg);
      i++;
    } else if (arg === '--fail-on-regression') {
      opts.failOnRegression = true;
    } else if (arg === '--fail-on-incomplete') {
      opts.failOnIncomplete = true;
    } else if (arg.startsWith('--')) {
      throw new Error(`Unknown option: ${arg}`);
    } else {
      positional.push(arg);
    }
  }

  return { positional, opts };
}

function writeMarkdown(markdown, outPath) {
  if (outPath) {
    mkdirSync(path.dirname(path.resolve(outPath)), { recursive: true });
    writeFileSync(outPath, markdown, 'utf8');
  }
  process.stdout.write(markdown);
}

function main(argv = process.argv.slice(2)) {
  let parsed;
  try {
    parsed = parseCliArgs(argv);
  } catch (err) {
    console.error(`Error: ${err.message}`);
    process.exit(2);
  }
  const { positional, opts } = parsed;

  if (opts.summaryFile) {
    const raw = JSON.parse(readFileSync(opts.summaryFile, 'utf8'));
    const summary = summarizeJmhResults(raw);
    const md = formatSummaryMarkdown(summary, { title: opts.title });
    writeMarkdown(md, opts.markdownOut);
    return;
  }

  if (positional.length !== 2) {
    console.error(
      'Usage: node .github/scripts/compare-jmh.mjs <base.json> <head.json> ' +
      '[--alloc-threshold 5] [--time-threshold 10] [--alloc-min-bytes 64] ' +
      '[--markdown-out <file>] [--fail-on-regression] [--fail-on-incomplete]\n' +
      '   or: node .github/scripts/compare-jmh.mjs --summary <results.json> ' +
      '[--title <heading>] [--markdown-out <file>]'
    );
    process.exit(2);
  }

  const baseResults = JSON.parse(readFileSync(positional[0], 'utf8'));
  const headResults = JSON.parse(readFileSync(positional[1], 'utf8'));
  const comparison = compareJmhResults(baseResults, headResults, {
    allocThreshold: opts.allocThreshold,
    timeThreshold: opts.timeThreshold,
    allocMinBytes: opts.allocMinBytes,
  });
  const md = formatMarkdownReport(comparison, {
    baseRef: opts.baseRef,
    headRef: opts.headRef,
  });
  writeMarkdown(md, opts.markdownOut);

  if (
    (opts.failOnRegression && comparison.summary.totalRegressions > 0) ||
    (opts.failOnIncomplete && comparison.summary.incomplete)
  ) {
    process.exit(1);
  }
}

const isMain =
  process.argv[1] &&
  path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);

if (isMain) {
  main();
}
