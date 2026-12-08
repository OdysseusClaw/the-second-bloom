# Analytic bridge: checked Lean proof

**Verified on Lean 4.26.0 and mathlib 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67.** The complete proof is in [Analytic.lean](SecondBloom/Analytic.lean); it has no placeholders or project axioms. The kernel report for the main theorem lists only propext, Classical.choice, and Quot.sound. The proof reuses the pinned toolchain and mathlib cache supplied in the formal project; no separate toolchain was installed for it.

## Exact scope

Let P be the probability measure on environments, p(n,ω) a probability measure on ℝ, and q a fixed square-integrable probability measure on ℝ. Write m(n,ω) for the centroid of p(n,ω) and m(q) for the centroid of q. If the Kolmogorov distance sup_t |F_{p(n,ω)}(t) − F_q(t)| tends to zero in probability and the annealed square tails satisfy

    lim_{R→∞} sup_n E_P[ ∫ x² 1{|x|>R} dp(n,ω)(x) ] = 0,

then E_P[(m(n,ω) − m(q))²] tends to zero. When m(q)=0 this is precisely vanishing mean square of the random centroid; more generally its variance vanishes. No continuity, Gaussianity, coordinate independence, association, tree geometry, or rate assumption is used. The bounds hold even for atomic target laws. This is the necessity direction of the variance criterion, independent of whatever model supplies the sufficiency direction.

Lean quantifies over actual probability measures; it assumes finite second moment for each realized measure and integrability/measurability of the required moment maps. These hypotheses are technical and are automatic for a finite weighted empirical profile with deterministic weights and square-integrable measurable coordinates. For a jointly measurable probability kernel with an integrable annealed second moment, conditional second-moment finiteness holds almost surely; one can replace the exceptional profiles by δ₀ without changing convergence or the integrals. Tail cutoffs in the code run over natural numbers, equivalent to real cutoffs by monotonicity. It assumes neither convergence of any unbounded moment nor any bound on the random centroid's variance. Integrability of the actual squared centroid error is derived in the proof before invoking monotonicity of the Bochner integral.

## Verified proof steps

1. The shifted clip x ↦ max(−R,min(R,x))+R is nonnegative, bounded by 2R, and on thresholds 0<t<2R its strict survival event is exactly x>t−R. Layer cake and complement turn its expectation into ∫_{(0,2R)}(1−F(t−R))dt. Strict tails match the right-continuous CDF at atoms; the treatment of endpoints is by zero measure/support, not by continuity of the target law.
2. The difference of two clipped means is bounded by 2R times their Kolmogorov distance. This is derived in Lean, not assumed. Comparison of exceedance events passes convergence in probability to the clipped means. Separately, the weak-profile theorem accepts this ordinary bounded-test convergence directly and does not require uniform CDF convergence.
3. Jensen bounds the square of each actual-minus-clipped mean by the corresponding squared-value tail. The deterministic target tail vanishes by dominated convergence. The annealed tail is exactly the displayed assumption, not a bound on the squared centroid. Fixed-cutoff clipped mean differences are bounded, so convergence in measure upgrades to convergence of their squared integrals by the subsequence characterization and dominated convergence.
4. A three-term square bound and the order “choose R, then n” finish the argument. The CDF assumption is not repeated at the level of means except as a lemma proved in step 2.

## What this does not certify

- The dependency-to-variance inequality, model-specific annealed CLT or W₂ limit, and extension of positive association to an actual graph are separate mathematical claims. This layer does not assume or prove a CLT for shortest-path minima.
- Uniformly bounded annealed second moments alone do not suffice: take random profile δ_{√n} on an environment event of probability 1/n and δ₀ otherwise (q=δ₀). Kolmogorov distance vanishes in probability and annealed second moments equal 1, but the random centroid's squared expectation stays at 1. The missing condition is the squared-tail uniform integrability.
- This models weighted discovery coverage on a specified common clock. None of these conclusions is an adoption law, a universality law for real R&D, or a statement about persistent structure across scales.
