#!/usr/bin/env python3
"""Finite checks of the shared-prefix CLT diagnostic, not R&D data."""
import json
import math
from pathlib import Path

import numpy as np


def exact_overlap(depth, stem, groups):
    # Given same group, the number of matching binary choices is truncated geometric.
    tail = depth - stem
    length = np.r_[0, stem + np.arange(tail + 1)] / depth
    mass = np.r_[1 - 1 / groups, [2.0 ** (-j - 1) / groups for j in range(tail)],
                 2.0 ** (-tail) / groups]
    assert math.isclose(mass.sum(), 1)
    mean = float(mass @ length)
    variance = float(mass @ (length - mean) ** 2)
    pair_excess = 3 * variance / (1 - mean) ** 2 - 1 / (depth * (1 - mean))
    return {"mean_overlap": mean, "overlap_variance": variance, "pair_excess": pair_excess}


def simulate(depth, stem, groups, runs, rng):
    # 0/1 noise plus a deterministic duration of one round per edge.
    # Generate whole realizations; each edge clock is shared by all its descendants.
    profile = np.zeros(depth + 1)
    means, pair_2, pair_4 = [], [], []
    for start in range(0, runs, 64):
        batch = min(64, runs - start)
        times = rng.binomial(stem, .5, size=(batch, groups)).astype(np.int16)
        for _ in range(depth - stem):
            times = np.repeat(times, 2, axis=1)
            times += rng.integers(0, 2, size=times.shape, dtype=np.int16)
        profile += np.bincount(times.ravel(), minlength=depth + 1) / times.shape[1]
        means.extend((2 * times.mean(axis=1) - depth) / np.sqrt(depth))
        centered = 2 * (times - times.mean(axis=1, keepdims=True)) / np.sqrt(depth)
        v = (centered ** 2).mean(axis=1)
        pair_2.extend(2 * v)
        pair_4.extend(2 * (centered ** 4).mean(axis=1) + 6 * v ** 2)
    expected = np.array([math.comb(depth, k) / 2 ** depth for k in range(depth + 1)])
    return {"launch_centroid_variance": float(np.var(means)),
            "pooled_cdf_error_vs_exact_binomial": float(np.max(np.abs(np.cumsum(profile / runs - expected)))),
            "pair_excess": float(np.mean(pair_4) / np.mean(pair_2) ** 2 - 3)}


def main():
    seed, runs = 20261208, 4096
    rng = np.random.default_rng(seed)
    x = {"clock": "independent 1 or 2 rounds per edge with equal probability",
         "seed": seed, "realized_trees_per_topology": runs, "exact": {}}
    layouts = {"common_trunk": (1, 4), "two_trunks": (2, 2)}
    for depth in (16, 64, 256):
        x["exact"][depth] = {k: exact_overlap(depth, depth // div, groups)
                             for k, (groups, div) in layouts.items()}
    x["realized_depth_16"] = {k: simulate(16, 16 // div, groups, runs, rng)
                              for k, (groups, div) in layouts.items()}
    for k, actual in x["realized_depth_16"].items():
        expected = x["exact"][16][k]
        assert abs(actual["launch_centroid_variance"] - expected["mean_overlap"]) < .025
        assert actual["pooled_cdf_error_vs_exact_binomial"] < .018
        assert abs(actual["pair_excess"] - expected["pair_excess"]) < .05
    assert x["exact"][256]["common_trunk"]["overlap_variance"] < .001
    assert abs(x["exact"][256]["two_trunks"]["pair_excess"] - 1 / 3) < .01
    output = json.dumps(x, indent=2) + chr(10)
    Path(__file__).with_name("shared_delays_summary.json").write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
