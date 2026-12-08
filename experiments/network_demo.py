#!/usr/bin/env python3
"""Exhaustive finite check of the centroid bound for actual route minima."""
from fractions import Fraction as Q
from itertools import product
import json

# A directed acyclic graph; infer all admissible routes from the edge list.
EDGES = (('S', 'A'), ('S', 'B'), ('A', 't0'), ('B', 't0'),
         ('A', 't1'), ('B', 't1'), ('A', 'C'), ('B', 'C'),
         ('C', 't2'), ('A', 't2'))


def routes_to(target, source='S'):
    if source == target:
        yield ()
    else:
        for i, (u, v) in enumerate(EDGES):
            if u == source:
                for tail in routes_to(target, v):
                    yield (i,) + tail


ROUTES = tuple(tuple(routes_to(f't{i}')) for i in range(3))
assert tuple(map(len, ROUTES)) == (2, 2, 3)
WEIGHTS = (Q(1, 2), Q(1, 3), Q(1, 6))
ENVIRONMENTS = tuple(product((1, 2), repeat=10))


def arrival(env, allow_alternates=True):
    return tuple(min(sum(env[e] for e in route) for route in (rs if allow_alternates else rs[:1])) for rs in ROUTES)


def mean(xs):
    return sum(xs) / len(xs)


def cov(xs, ys):
    return mean(tuple(x*y for x, y in zip(xs, ys, strict=True))) - mean(xs) * mean(ys)


def centroid(xs, f=lambda x: x):
    return sum(w * f(x) for w, x in zip(WEIGHTS, xs, strict=True))


def main():
    assert sum(WEIGHTS) == 1
    data = {env: arrival(env) for env in ENVIRONMENTS}
    checks = 0
    for env, times in data.items():
        for i, delay in enumerate(env):
            if delay == 2:
                continue
            increased = env[:i] + (2,) + env[i+1:]
            assert all(a <= b for a, b in zip(times, data[increased], strict=True))
            checks += 1
    center = tuple(centroid(xs) for xs in data.values())
    var_center = cov(center, center)
    fixed_center = tuple(centroid(arrival(env, False)) for env in ENVIRONMENTS)
    fixed_mass = [sum(w for w, rs in zip(WEIGHTS, ROUTES, strict=True) if e in rs[0]) for e in range(10)]
    overlap = sum(p*p for p in fixed_mass) / 4
    assert cov(fixed_center, fixed_center) == overlap and var_center != overlap
    assert any(arrival(x) != arrival(x, False) for x in ENVIRONMENTS)
    probes = {'clipped ramp': lambda x: min(1, max(0, x - 2)), 'absolute deviation': lambda x: abs(x - Q(7, 2)),
              'folded triangle': lambda x: max(0, 1 - abs(x - Q(7, 2)))}
    observed = {}
    for name, f in probes.items():
        cf = tuple(centroid(xs, f) for xs in data.values())
        cp = tuple(x + y for x, y in zip(center, cf, strict=True))
        cm = tuple(x - y for x, y in zip(center, cf, strict=True))
        cov_gain = cov(cp, cm)
        var_f = cov(cf, cf)
        assert cov_gain == var_center - var_f >= 0
        observed[name] = {'probe_variance': str(var_f), 'polarized_covariance': str(cov_gain)}
    print(json.dumps({'environments': len(data), 'monotone_single_edge_changes_verified': checks,
                      'centroid_variance_route_minima': str(var_center),
                      'centroid_variance_fixed_paths': str(overlap), 'probes_Lipschitz_1': observed}, indent=2))


if __name__ == '__main__':
    main()
