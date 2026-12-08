# Checked Lean scope

The Lean library uses finite weighted cohorts with arbitrary finite design and atom sets, design-specific deterministic offsets, and one deterministic affine clock per row. Signed coefficients are allowed in the exact identities. The statistical interpretation of weighted profiles uses nonnegative weights summing to one.

- **Additive.lean:** exact normalized covariance for each pair of targets, exact variance of a pair difference, and the identity between cohort-weighted covariance and the variance of the realized centroid. These identities require only pairwise independence and square integrability of atoms; the common clock's location cancels out. The formulas are mathematical clock formulas for positive scales (Lean's total division makes the algebraic equalities true at zero as well).
- **Concentration.lean:** variance polarization converts nonnegative covariance of the two increasing perturbed tests into a bound by the Lipschitz constant squared times centroid variance; in the additive model this is the overlap. This module explicitly takes profile association as a hypothesis.
- **Limits.lean:** vanishing additive overlap, profile association, and annealed expectation convergence give single-run test convergence in probability; the converse link established here is that centroid mean-square convergence implies vanishing overlap. Bias–variance and the Markov step are checked, not assumptions.
- **Empirical.lean:** constructs the weighted probability measure, and identifies its test integrals with the finite sums used above.

- **Analytic.lean:** proves that uniform CDF convergence in probability plus uniformly integrable squared tails forces mean-square convergence of the realized centroid. This is the analytic necessity step and applies even to atomic limiting laws. See [proof notes](ANALYTIC.md).

These statements do not establish the annealed CLT, Harris association from independent coordinates, shortest-route measurability/association, the full abstract pair-law equivalence, or a universal empirical/adoption claim. The passage from test convergence to uniform CDF convergence at continuous limits is presented in the [paper proof](../docs/theorems.md), not in Lean. The current audit covers 11 exported declarations. The library compiles against the toolchain pinned in [TOOLCHAIN.md](TOOLCHAIN.md). To verify:

```sh
lake build
lake env lean Audit.lean
```

The audit for the exported core reported only `propext`, `Classical.choice`, and `Quot.sound` (the Lean standard axioms), and no `sorryAx`.
