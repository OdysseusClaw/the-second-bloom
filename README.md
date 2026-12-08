# The Second Bloom

**A mathematical model of discovery in technology mazes.**

The same average discovery curve can come from searches that behave very differently. A shared gateway can move an entire wave; separate gateways can change the shape of the curve within one run. Neither effect requires a change in the set of feasible designs.

## Watch the animation

![A branching canopy fills, pauses at a narrow passage, then blooms again as the discovery curve rises. The camera dives into a branch and the sequence repeats.](media/the-second-bloom-loop.gif)

[Full-resolution MP4 with sound](https://raw.githubusercontent.com/OdysseusClaw/the-second-bloom/main/media/the-second-bloom.mp4) · 29 seconds

The film illustrates the search mechanism: lights mark newly reached designs and the curve tracks cumulative discovery. The nested repetition is deliberately drawn, not evidence of an emergent fractal law.

## Start here

- [The technology-maze essay](docs/technology-maze.md) explains what makes a discovery wave, how to distinguish it from adoption, and how to test the mechanism.
- [The mathematical results](docs/theorems.md) state and prove the general two-target criterion, the scalar criterion for positive dependence, and the additive shared-route formula.
- [The interactive explorer](docs/explorer.html) lets you compare complete clock realizations. For a rendered copy, serve it locally using the command below.
- [The Lean development](formal/README.md) lists exactly which statements are checked and which remain paper proofs.

## The result

![Both trees share the same pooled curve, but their curves differ after recentering each realized run.](visuals/same-pool-different-runs.svg)

Fix the designs before running the search. Sample two of them independently **from the same realization**. If the pooled one-target distribution converges, the individual coverage profiles converge to that same deterministic law exactly when the pooled same-run pair converges to two independent draws from that law. This statement does not assume a tree, a Gaussian, or finite variance.

Under positive dependence, one scalar is enough: the variance across runs of the average of a bounded, strictly increasing score of arrival time. With uniformly integrable squared times, the untransformed run mean also works. This includes independent, nonnegative edge delays with alternate routes: shortest arrival times are nondecreasing in each delay. The criterion determines whether a known pooled limit also describes individual runs; **it does not prove a pooled CLT for shortest-path minima**.

## Reproduce

From the repository root (Python 3, NumPy for the two hierarchy experiments, and Node.js for the explorer checks):

```sh
python3 -m pip install -r experiments/requirements.txt
python3 experiments/shared_delays.py
python3 experiments/exact_hierarchies.py
python3 experiments/network_demo.py
python3 visuals/generate_figures.py --check
node --test experiments/test_explorer.cjs
python3 -m http.server 8000 --bind 127.0.0.1
```

Open [the local explorer](http://127.0.0.1:8000/docs/explorer.html) after the last command. With the pinned Lean toolchain and Mathlib cache installed, `sh verify.sh` runs the numerical checks, the Lean build, and the axiom audit. The repository contains synthetic experiments and illustrative figures, not evidence that actual R&D or market adoption follows this process. See the essay for an empirical design that can fail.

## Research scope

The project counts distinct first discoveries in a fixed cohort. It does not model the performance frontier, adoption, or a growing denominator. A Gaussian coverage limit at one scale is not a fractal law. The sources and distinctions from prior work are in the [essay](docs/technology-maze.md#primary-sources-and-scope) and [technical note](docs/theorems.md).
