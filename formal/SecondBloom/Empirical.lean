import SecondBloom.Limits

/-! # The realized weighted empirical probability measure -/

open scoped BigOperators ProbabilityTheory ENNReal
open MeasureTheory ProbabilityTheory

namespace SecondBloom

variable {V Ω : Type*} [Fintype V]

/-- Dirac mass at each same-run arrival, with its deterministic cohort weight. -/
noncomputable def empirical (w : V → ℝ) (Y : V → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  ∑ v, ENNReal.ofReal (w v) • Measure.dirac (Y v ω)

/-- Nonnegative weights summing to one make each realized measure a probability. -/
theorem empirical_isProbability (w : V → ℝ) (Y : V → Ω → ℝ) (ω : Ω)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1) : IsProbabilityMeasure (empirical w Y ω) where
  measure_univ := by
    rw [empirical, Measure.finset_sum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hw v), hw₁, ENNReal.ofReal_one]

omit [Fintype V] in
private theorem integrable_empirical_term (w : V → ℝ) (Y : V → Ω → ℝ) (ω : Ω)
    (f : ℝ → ℝ) (v : V) : Integrable f (ENNReal.ofReal (w v) • Measure.dirac (Y v ω)) :=
  (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

/-- Every real-valued test is integrable in the realized finite support law. -/
theorem integrable_empirical (w : V → ℝ) (Y : V → Ω → ℝ) (ω : Ω) (f : ℝ → ℝ) :
    Integrable f (empirical w Y ω) :=
  integrable_finset_sum_measure.2 fun v _ ↦ integrable_empirical_term w Y ω f v

/-- Evaluating any test against the empirical measure equals the weighted profile statistic. -/
theorem integral_empirical (w : V → ℝ) (Y : V → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω)
    (hw : ∀ v, 0 ≤ w v) : (∫ x, f x ∂empirical w Y ω) = testAverage w Y f ω := by
  unfold empirical testAverage
  rw [integral_finset_sum_measure (fun v _ ↦ integrable_empirical_term w Y ω f v)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw v), smul_eq_mul]

end SecondBloom
