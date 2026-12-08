/* The Second Bloom • finite shared-delay experiment. No network dependencies. */
(function () {
  'use strict';
  const depth = 16;
  function random(seed) {
    let x = seed >>> 0;
    return () => {
      x = (x + 0x6d2b79f5) >>> 0;
      let z = Math.imul(x ^ (x >>> 15), x | 1);
      z ^= z + Math.imul(z ^ (z >>> 7), z | 61);
      return ((z ^ (z >>> 14)) >>> 0) / 4294967296;
    };
  }
  function binomial(n) {
    const mass = [2 ** -n];
    for (let k = 1; k <= n; k++) mass.push(mass[k - 1] * (n + 1 - k) / k);
    return mass;
  }
  function realize(groups, seed) {
    if (![1, 2].includes(groups)) throw new RangeError('Choose one or two trunks.');
    const sample = random(seed);
    const noise = () => +(sample() >= 0.5);
    const stem = groups === 1 ? 4 : 8;
    const histograms = [];
    const trunks = [];
    for (let j = 0; j < groups; j++) {
      let x = 0;
      for (let i = 0; i < stem; i++) x += noise();
      trunks.push(stem + x);
      const hits = new Array(depth + 1).fill(0);
      function branch(time, remaining) {
        if (remaining === 0) { hits[time]++; return; }
        branch(time + noise(), remaining - 1);
        branch(time + noise(), remaining - 1);
      }
      branch(x, depth - stem);
      histograms.push(hits.map(h => h / 2 ** (depth - stem)));
    }
    const mass = histograms[0].map((_, i) => histograms.reduce((sum, h) => sum + h[i], 0) / groups);
    const mean = mass.reduce((sum, p, k) => sum + (depth + k) * p, 0);
    return {mass, histograms, trunks, mean, leaves: 2 ** (depth - stem) * groups};
  }
  if (typeof module !== 'undefined') module.exports = {binomial, realize};
  if (typeof document === 'undefined') return;
  const $ = id => document.getElementById(id);
  const dims = {left: 56, right: 660, top: 27, bottom: 280};
  const pool = binomial(depth);
  const format = new Intl.NumberFormat('en-US');
  const rounded = x => Math.round(100 * x) / 100;
  function chartPaths(mass, offset, rate) {
    const sx = x => dims.left + (dims.right - dims.left) * (x + 9.5) / 19;
    const sy = y => dims.bottom - (dims.bottom - dims.top) * y;
    let total = 0, d = 'M ' + dims.left + ' ' + dims.bottom;
    for (const [k, p] of mass.entries()) {
      const t = k + depth - offset;
      if (rate) {
        const y = sy(p / .5);
        d += ' H ' + rounded(sx(t - .5)) + ' V ' + rounded(y) + ' H ' + rounded(sx(t + .5)) + ' V ' + dims.bottom;
      } else {
        total += p;
        d += ' H ' + rounded(sx(t)) + ' V ' + rounded(sy(total));
      }
    }
    return d + ' H ' + dims.right;
  }
  function render() {
    const groups = +document.querySelector('input[name="trunks"]:checked').value;
    const rate = $('rate').checked;
    const center = $('center').checked;
    const input = $('seed').valueAsNumber;
    const seed = Number.isFinite(input) ? Math.min(4294967295, Math.max(0, Math.trunc(input))) : 128;
    const run = realize(groups, seed);
    $('pooled').setAttribute('d', chartPaths(pool, 24, rate));
    $('observed').setAttribute('d', chartPaths(run.mass, center ? run.mean : 24, rate));
    $('center').setAttribute('aria-describedby', 'clock-note');
    $('clock-note').textContent = center
      ? 'The selected run is centered on its own mean. The reference stays the launch-pooled law centered on its expected mean.'
      : 'Zero is the expected arrival time (24 rounds). The observed run uses the same origin as the pooled reference.';
    $('trunk-readout').textContent = run.trunks.join(' / ') + (groups === 1 ? ' rounds' : ' rounds, by branch');
    $('leaves').textContent = format.format(run.leaves) + ' designs';
    $('centroid').textContent = run.mean.toFixed(2) + ' rounds';
    $('rate-axis').textContent = rate ? 'New designs per round' : 'Coverage';
    document.querySelectorAll('.y-tick').forEach((el, j) => { el.textContent = (rate ? 50 : 100) * (4 - j) / 4 + '%'; });
  }
  for (const node of document.querySelectorAll('input')) node.addEventListener('input', render);
  $('new-seed').addEventListener('click', () => {
    $('seed').value = ((($('seed').valueAsNumber || 0) >>> 0) + 1) >>> 0;
    render();
  });
  render();
})();
