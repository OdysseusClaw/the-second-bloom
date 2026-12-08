# Figures

Regenerate with `python3 visuals/generate_figures.py` from the repository root; add `--check` to verify the checked-in SVGs are up to date. The generator uses only the Python 3 standard library. Both graphics are original vectors with system font fallbacks and no external assets.

## 1 · Same pooled curve, different runs

[Open the SVG](same-pool-different-runs.svg). Suggested alt text: “One pooled discovery curve for both trees, but after centering by each run’s mean, the shared stem gives a Gaussian curve and the two stems give a mixture of two shifted curves.”

Each edge takes one or two rounds with equal probability, independently across edges and resampled across runs. A target has depth *n* in both trees, so the pooled discovery time is exactly *n* + Binomial(*n*, 1/2) at every depth. Pooling means averaging each run’s coverage curve, with equal weight for designs within that run. The top panel shows the shared standard normal limit with launch-clock time centered by 3*n*/2 and scaled by √*n*/2. The lower panels instead subtract the realized mean of each run and retain the same time unit √*n*/2. A has a centered normal limit with variance 3/4. B illustrates one conditional limiting profile: an equal mixture with component variance 1/2 and **chosen** component means −1 and +1. The dashed curve repeats A for comparison. The B offsets are neither fitted nor simulated, and B need not have two visible rate peaks in a given run. The vertical axis is the share of designs discovered in a fixed cohort, not market adoption.

## 2 · Where the delay is shared

[Open the SVG](shared-stem-hierarchy.svg). Suggested alt text: “Tree A has one stem spanning the first quarter of every path; tree B splits at the root into two stems, each spanning the first half of its branch’s paths.”

In A, all leaf times inherit a common stem delay, followed by a full binary subtree. In B, each half of the cohort inherits its own disjoint stem delay, followed by a full binary subtree. All paths have the same depth *n*, a multiple of four. Only the labelled stem and subtree depths are quantitative; the drawn leaves are schematic.
