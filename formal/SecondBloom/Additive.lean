import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Ring

/-!
# Additive path families on a deterministic clock

A finite design cohort assigns a real coefficient to each independent random atom.
For ordinary paths the coefficients are incidence indicators. The same deterministic
location and scale are applied to every design; the input offsets may differ by design.
The finite covariance identities allow signed coefficients; a concentration criterion
requires additional hypotheses and must not assume signed cancellations imply weak convergence.
-/

open scoped BigOperators ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace SecondBloom

variable {V E Ω : Type*} [Fintype V] [Fintype E] [MeasurableSpace Ω]

/-- Arrival time on one common deterministic affine clock. No topology is imposed
on the design/atom incidence matrix. -/
noncomputable def arrival (a : V → E → ℝ) (b : V → ℝ) (m s : ℝ)
    (X : E → Ω → ℝ) (v : V) (ω : Ω) : ℝ :=
  ((b v + ∑ e, a v e * X e ω) - m) / s

/-- The cohort average of a test evaluated at the same-run arrival times. -/
noncomputable def testAverage (w : V → ℝ) (Y : V → Ω → ℝ)
    (f : ℝ → ℝ) (ω : Ω) : ℝ := ∑ v, w v * f (Y v ω)

/-- Normalized pair covariance predicted by the path coefficients and atom variances. -/
noncomputable def pairOverlap (a : V → E → ℝ) (s : ℝ)
    (q : E → ℝ) (v u : V) : ℝ :=
  ∑ e, (a v e / s) * (a u e / s) * q e

/-- Cohort-weighted overlap. For indicator incidence, this is the sum of atom variances
weighted by the squared fraction of cohort mass using the atom, divided by the clock variance. -/
noncomputable def overlap (a : V → E → ℝ) (w : V → ℝ) (s : ℝ) (q : E → ℝ) : ℝ :=
  ∑ e, (∑ v, w v * (a v e / s)) ^ 2 * q e

omit [Fintype V] [MeasurableSpace Ω] in
private theorem arrival_eq (a : V → E → ℝ) (b : V → ℝ) (m s : ℝ)
    (X : E → Ω → ℝ) (v : V) :
    arrival a b m s X v = fun ω ↦ (b v - m) / s + ∑ e, (a v e / s) * X e ω := by
  funext ω
  unfold arrival
  rw [div_eq_mul_inv, sub_mul, add_mul, Finset.sum_mul,
    div_eq_mul_inv (b v - m) s, sub_mul]
  rw [show (b v * s⁻¹ + ∑ e, (a v e * X e ω) * s⁻¹) - m * s⁻¹ =
      b v * s⁻¹ - m * s⁻¹ + ∑ e, (a v e * X e ω) * s⁻¹ by ring]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv]; ring

private theorem memLp_weightedSum {ι : Type*} [Fintype ι] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hX : ∀ e, MemLp (X e) 2 μ) (c : ι → ℝ) :
    MemLp (fun ω ↦ ∑ e, c e * X e ω) 2 μ :=
  memLp_finset_sum (s := Finset.univ) fun e _ ↦ (hX e).const_mul (c e)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : E → Ω → ℝ}

omit [Fintype V] in
/-- Every normalized arrival is square-integrable when the atoms are. -/
theorem memLp_arrival (hX : ∀ e, MemLp (X e) 2 μ) (a : V → E → ℝ)
    (b : V → ℝ) (m s : ℝ) (v : V) : MemLp (arrival a b m s X v) 2 μ := by
  rw [arrival_eq]
  exact (memLp_const ((b v - m) / s)).add (memLp_weightedSum hX (fun e ↦ a v e / s))

omit [Fintype V] in
/-- Off-diagonal atom covariances vanish; expanding the two finite sums leaves their
exact shared-atom contribution. Pairwise independence is enough for this identity. -/
theorem covariance_arrival (hX : ∀ e, MemLp (X e) 2 μ)
    (hI : Pairwise fun e k ↦ IndepFun (X e) (X k) μ)
    (a : V → E → ℝ) (b : V → ℝ) (m s : ℝ) (v u : V) :
    cov[arrival a b m s X v, arrival a b m s X u; μ] =
      pairOverlap a s (fun e ↦ Var[X e; μ]) v u := by
  have hv := (memLp_weightedSum hX (fun e ↦ a v e / s)).integrable (by norm_num)
  have hu := (memLp_weightedSum hX (fun e ↦ a u e / s)).integrable (by norm_num)
  rw [arrival_eq, arrival_eq, covariance_const_add_left hv, covariance_const_add_right hu,
    covariance_fun_sum_fun_sum (fun e ↦ (hX e).const_mul (a v e / s))
      (fun e ↦ (hX e).const_mul (a u e / s)), pairOverlap]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.sum_eq_single_of_mem e he]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hX e).aemeasurable]
    ring
  · intro k _ hke
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hI hke.symm).covariance_eq_zero (hX e) (hX k)]
    simp

omit [Fintype V] in
/-- Exact pair difference variance on the common deterministic clock. In incidence models,
a shared atom cancels from the difference. -/
theorem variance_arrival_sub (hX : ∀ e, MemLp (X e) 2 μ)
    (hI : Pairwise fun e k ↦ IndepFun (X e) (X k) μ)
    (a : V → E → ℝ) (b : V → ℝ) (m s : ℝ) (v u : V) :
    Var[fun ω ↦ arrival a b m s X v ω - arrival a b m s X u ω; μ] =
      ∑ e, (a v e / s - a u e / s) ^ 2 * Var[X e; μ] := by
  have hL := memLp_arrival hX a b m s v
  have hR := memLp_arrival hX a b m s u
  rw [variance_fun_sub hL hR, ← covariance_self hL.aemeasurable,
    ← covariance_self hR.aemeasurable]
  simp_rw [covariance_arrival hX hI, pairOverlap, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sampling two independent cohort labels corresponds to two independent sums of weights.
This algebraic identity needs no probability assumptions on the weights. -/
theorem weighted_pairOverlap (a : V → E → ℝ) (w : V → ℝ) (s : ℝ) (q : E → ℝ) :
    (∑ v, ∑ u, w v * w u * pairOverlap a s q v u) = overlap a w s q := by
  simp only [pairOverlap, overlap, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset E))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pow_two, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For any cohort of paths, overlap is exactly the variance of the same-run mean. -/
theorem variance_cohort_mean (hX : ∀ e, MemLp (X e) 2 μ)
    (hI : Pairwise fun e k ↦ IndepFun (X e) (X k) μ)
    (a : V → E → ℝ) (w b : V → ℝ) (m s : ℝ) :
    Var[testAverage w (arrival a b m s X) id; μ] = overlap a w s (fun e ↦ Var[X e; μ]) := by
  change Var[fun ω ↦ ∑ v, w v * arrival a b m s X v ω; μ] = _
  rw [variance_fun_sum (fun v ↦ (memLp_arrival hX a b m s v).const_mul (w v)),
    ← weighted_pairOverlap]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_arrival hX hI]
  ring

end SecondBloom
