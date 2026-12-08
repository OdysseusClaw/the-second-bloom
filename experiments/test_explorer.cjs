'use strict';
const assert = require('node:assert/strict');
const {binomial, realize} = require('../docs/explorer.js');
const pooled = binomial(16);
const sum = xs => xs.reduce((a,b) => a+b, 0);
assert.equal(sum(pooled), 1);
assert.deepEqual(pooled, [...pooled].reverse());
assert.equal(pooled[8] * 65536, 12870);
for (const groups of [1, 2]) {
  const output = realize(groups, 128);
  assert.deepEqual(output, realize(groups, 128));
  assert.notDeepEqual(output.mass, realize(groups, 129).mass);
  assert.equal(sum(output.mass), 1);
  assert.equal(output.leaves, groups === 1 ? 4096 : 512);
  assert.equal(output.trunks.length, groups);
  assert.ok(output.histograms.every(x => sum(x) === 1));
  assert.ok(output.mass.every((p,i) => p === sum(output.histograms.map(x => x[i])) / groups));
  assert.ok(output.mean >= 16 && output.mean <= 32);
}
assert.throws(() => realize(3, 128), RangeError);
console.log('Explorer: exact pooled law, whole-tree counts and deterministic seed checks passed.');
