#!/usr/bin/env python3
"""Deterministic coverage checks: every terminal design, no sampled runs."""
import csv
import json
import math
from pathlib import Path

import numpy as np


def distribution(weights):
    p = np.ones(1)
    for w in weights:
        new = np.zeros(len(p) + w)
        new[:len(p)] += p * .5
        new[w:] += p * .5
        p = new
    x = np.flatnonzero(p)
    return x.astype(float), p[x]


def explicit_tree(weights):
    t = np.zeros(1)
    for w in weights:
        t = np.concatenate((t + 1, t + 1 + w))
    x, count = np.unique(t - len(weights), return_counts=True)
    return x, count / len(t)


def metrics(weights, x, p):
    w = np.asarray(weights, dtype=float)
    variance = float(w @ w / 4)
    z = (x - w.sum() / 2) / math.sqrt(variance)
    cdf = p.cumsum()
    gaussian = np.array([.5 * math.erfc(-v / math.sqrt(2)) for v in z])
    ks = float(max(np.max(abs(cdf - gaussian)), np.max(abs(cdf - p - gaussian))))
    kurt = float((z**4) @ p - 3)
    shares = w**2 / (4 * variance)
    hhi = float(shares @ shares)
    assert math.isclose(float(p.sum()), 1, abs_tol=2e-12)
    assert abs(float(z @ p)) < 2e-12 and abs(float(z**2 @ p) - 1) < 2e-12
    assert abs(kurt + 2 * hhi) < 2e-10
    return dict(depth=len(w), terminal_designs=2**len(w), support_points=len(p),
                largest_gate_variance_share=float(max(shares)),
                effective_gate_count=1/hhi, excess_kurtosis=kurt,
                normal_kolmogorov_distance=ks), z, cdf


def jittered_tree(depth=14, seed=20261208):
    rng = np.random.default_rng(seed)
    w = np.array([3**j * 8**(depth-1-j) for j in range(depth)], dtype=np.int64)
    times = np.zeros(1, dtype=np.int64)
    for step in w:
        jitter = rng.integers(-step, step+1, size=(len(times), 2), dtype=np.int64)
        times = (times[:, None] + jitter + step * np.array([10, 20])).reshape(-1)
    nominal = 10 * int(w[0])
    band = nominal // 100
    assert np.all(np.diff(times) > 0)
    rows = []
    for j, step in enumerate(w):
        groups = times.reshape(2**j, -1)
        mid = groups.shape[1]//2
        gap = int(min(groups[:, mid] - groups[:, mid-1]))
        bound = int(8*step - 12*sum(w[j+1:]))
        assert gap >= bound > 0
        rows.append(dict(level=j+1, sibling_pairs=2**j, min_observed_gap=gap/nominal,
                         finite_worst_case_gap=bound/nominal,
                         survives_terminal_band=bound > band))
    return dict(depth=depth, seed=seed, ratio=.375, relative_jitter=.1,
                terminal_band=band/nominal, levels=rows), times/nominal


def main():
    out = Path(__file__).resolve().parent
    results, profiles = {}, {}
    for n in (8, 16, 64, 256, 4096):
        diffuse = [4 + j % 7 for j in range(n)]
        persistent = [8 * math.isqrt(n)] + diffuse
        for label, ws in [('diffuse', diffuse), ('persistent', persistent)]:
            x, p = distribution(ws)
            if n <= 16:
                x0, p0 = explicit_tree(ws)
                np.testing.assert_array_equal(x, x0)
                np.testing.assert_array_equal(p, p0)
            row, z, cdf = metrics(ws, x, p)
            results[f'{label}_{n}'] = row
            if n == 256:
                profiles[label] = (z, cdf)
    for ratio in (0.375, 0.50, 0.625):
        # The integer numerator is exact for r=a/b. The explicit time
        # enumerator can represent this grid exactly at depth 16.
        a, b = ratio.as_integer_ratio()
        w = [a**j * b**(15-j) for j in range(16)]
        x, p = explicit_tree(w)
        row, z, cdf = metrics(w, x, p)
        gap = [w[k] - sum(w[k+1:]) for k in range(len(w)-1)]
        row['prefix_split_gaps_all_scales'] = all(g > 0 for g in gap)
        row['largest_level_branch_gap_raw_time'] = gap[0] / b**15
        results[f'geometric_{ratio:.3f}'] = row
        profiles[f'ratio_{ratio:.3f}'] = (z, cdf)
    assert results['diffuse_256']['normal_kolmogorov_distance'] < .004
    assert results['persistent_4096']['normal_kolmogorov_distance'] > .025
    assert results['geometric_0.375']['prefix_split_gaps_all_scales']
    assert not results['geometric_0.625']['prefix_split_gaps_all_scales']
    assert abs(results['geometric_0.500']['excess_kurtosis'] + 1.2) < 1e-6
    (out / 'exact_summary.json').write_text(json.dumps(results, indent=2) + '\n')
    jitter, arrival = jittered_tree()
    (out / 'jitter_summary.json').write_text(json.dumps(jitter, indent=2) + '\n')
    print('Nonidentical gates:', sum(row['sibling_pairs'] for row in jitter['levels']),
          'all meet the gap bound; terminal-band guaranteed levels:',
          [row['level'] for row in jitter['levels'] if row['survives_terminal_band']])
    with (out / 'jitter_profile.csv').open('w', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(['time', 'coverage'])
        for t in np.linspace(arrival[0], arrival[-1], 1801):
            writer.writerow([f'{t:.8f}', f'{np.searchsorted(arrival, t, side="right")/len(arrival):.10f}'])
    with (out / 'coverage_profiles.csv').open('w', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(['model', 'standard_time', 'coverage'])
        for name, (z, cdf) in profiles.items():
            for t in np.linspace(-3.8, 3.8, 761):
                i = int(np.searchsorted(z, t, side='right'))
                writer.writerow([name, f'{t:.4f}', f'{cdf[i-1] if i else 0:.10f}'])
    for name, m in results.items():
        print(name, 'KS', round(m['normal_kolmogorov_distance'], 6),
              'largest gate share', round(m['largest_gate_variance_share'], 6),
              'excess kurtosis', round(m['excess_kurtosis'], 6))


if __name__ == '__main__':
    main()
