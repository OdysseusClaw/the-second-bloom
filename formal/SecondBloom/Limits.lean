import SecondBloom.Concentration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # From finite variance bounds to same-run convergence -/

open scoped BigOperators ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter

namespace SecondBloom

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Bias–variance decomposition for square loss around a deterministic limit. -/
theorem integral_sq_sub_eq {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) (c : ℝ) :
    (∫ ω, (Z ω - c) ^ 2 ∂μ) = Var[Z; μ] + (μ[Z] - c) ^ 2 := by
  have hU : MemLp (fun ω ↦ Z ω - c) 2 μ := hZ.sub (memLp_const c)
  have hEq := variance_eq_sub hU
  rw [variance_sub_const hZ.aestronglyMeasurable, integral_sub (hZ.integrable (by norm_num))
    (integrable_const c)] at hEq
  simp only [integral_const, probReal_univ, one_smul] at hEq
  change Var[Z; μ] = (∫ ω, (Z ω - c) ^ 2 ∂μ) - (μ[Z] - c) ^ 2 at hEq
  linarith only [hEq]

/-- A vanishing upper bound on the variance and convergence of the annealed mean
force mean-square convergence of the realized observable. -/
theorem tendsto_integral_sq_sub_of_variance_le {ι : Type*} {l : Filter ι}
    (Z : ι → Ω → ℝ) (hZ : ∀ n, MemLp (Z n) 2 μ) (A : ι → ℝ) (c : ℝ)
    (hVar : ∀ n, Var[Z n; μ] ≤ A n) (hA : Tendsto A l (𝓝 0))
    (hMean : Tendsto (fun n ↦ μ[Z n]) l (𝓝 c)) :
    Tendsto (fun n ↦ ∫ ω, (Z n ω - c) ^ 2 ∂μ) l (𝓝 0) := by
  have hBias := (hMean.sub_const c).pow 2
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0)] at hBias
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hA.add hBias) ?_ ?_
  · intro n
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · intro n
    dsimp
    rw [integral_sq_sub_eq (hZ n)]
    exact add_le_add (hVar n) le_rfl

/-- The same concentration also holds in probability (measure), via Markov applied
to the squared error. -/
theorem tendstoInMeasure_of_integral_sq_sub {ι : Type*} {l : Filter ι}
    (Z : ι → Ω → ℝ) (hZ : ∀ n, MemLp (Z n) 2 μ) (c : ℝ)
    (h : Tendsto (fun n ↦ ∫ ω, (Z n ω - c) ^ 2 ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ Z l (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hb : Tendsto (fun n ↦ (∫ ω, (Z n ω - c) ^ 2 ∂μ) / ε ^ 2) l (𝓝 0) := by
    simpa only [zero_div] using h.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
  let W : Ω → ℝ := fun ω ↦ Z n ω - c
  have hW : MemLp W 2 μ := (hZ n).sub (memLp_const c)
  -- Markov for the nonnegative square, not Chebyshev around the random variable's mean.
  have hsq : Integrable (fun ω ↦ W ω ^ 2) μ := hW.integrable_sq
  rw [show {ω | ε ≤ ‖Z n ω - c‖} = {ω | ε ^ 2 ≤ W ω ^ 2} by
    ext ω
    change ε ≤ ‖W ω‖ ↔ ε ^ 2 ≤ W ω ^ 2
    rw [Real.norm_eq_abs, ← sq_abs (W ω), sq_le_sq₀ hε.le (abs_nonneg _)]]
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hsq _

section AdditiveLimit

variable {ι : Type*} {l : Filter ι} {V E : ι → Type*}
variable [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]

/-- For an associated additive path family, vanishing overlap and convergence
of the annealed test statistic imply convergence of that test in probability.
Rows may have unrelated atom and design sets or deterministic affine clocks. -/
theorem additive_test_tendstoInMeasure
    (a : ∀ n, V n → E n → ℝ) (w b : ∀ n, V n → ℝ) (m s : ι → ℝ)
    (X : ∀ n, E n → Ω → ℝ)
    (hX : ∀ n e, MemLp (X n e) 2 μ)
    (hI : ∀ n, Pairwise fun e k ↦ IndepFun (X n e) (X n k) μ)
    (hA : ∀ n, AssociatedProfile (w n) (arrival (a n) (b n) (m n) (s n) (X n)) μ)
    (f : ℝ → ℝ) (L c : ℝ) (hL : ∀ x y : ℝ, |f y - f x| ≤ L * |y - x|)
    (hf : ∀ n, MemLp (testAverage (w n) (arrival (a n) (b n) (m n) (s n) (X n)) f) 2 μ)
    (hOverlap : Tendsto (fun n ↦ overlap (a n) (w n) (s n) (fun e ↦ Var[X n e; μ])) l (𝓝 0))
    (hMean : Tendsto (fun n ↦ μ[testAverage (w n) (arrival (a n) (b n) (m n) (s n) (X n)) f])
      l (𝓝 c)) :
    TendstoInMeasure μ
      (fun n ↦ testAverage (w n) (arrival (a n) (b n) (m n) (s n) (X n)) f) l (fun _ ↦ c) := by
  let Z := fun n ↦ testAverage (w n) (arrival (a n) (b n) (m n) (s n) (X n)) f
  let A := fun n ↦ L ^ 2 * overlap (a n) (w n) (s n) (fun e ↦ Var[X n e; μ])
  have hVar (n : ι) : Var[Z n; μ] ≤ A n :=
    variance_additive_testAverage_le (hX n) (hI n) (a n) (w n) (b n) (m n) (s n) f
      (hA n) L hL (hf n)
  have hAT : Tendsto A l (𝓝 0) := by simpa only [mul_zero] using hOverlap.const_mul (L ^ 2)
  exact tendstoInMeasure_of_integral_sq_sub Z hf c
    (tendsto_integral_sq_sub_of_variance_le Z hf A c hVar hAT hMean)

/-- In the reverse direction, mean-square convergence of the realized centroid
implies vanishing overlap. No association premise is needed for this implication. -/
theorem tendsto_overlap_of_centroid_meanSquare
    (a : ∀ n, V n → E n → ℝ) (w b : ∀ n, V n → ℝ) (m s : ι → ℝ)
    (X : ∀ n, E n → Ω → ℝ)
    (hX : ∀ n e, MemLp (X n e) 2 μ)
    (hI : ∀ n, Pairwise fun e k ↦ IndepFun (X n e) (X n k) μ)
    (c : ℝ)
    (h : Tendsto (fun n ↦ ∫ ω,
      (testAverage (w n) (arrival (a n) (b n) (m n) (s n) (X n)) id ω - c) ^ 2 ∂μ)
      l (𝓝 0)) :
    Tendsto (fun n ↦ overlap (a n) (w n) (s n) (fun e ↦ Var[X n e; μ])) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · intro n
    dsimp
    rw [← variance_cohort_mean (hX n) (hI n) (a n) (w n) (b n) (m n) (s n)]
    exact variance_nonneg _ _
  · intro n
    dsimp
    have hId : MemLp (testAverage (w n) (arrival (a n) (b n) (m n) (s n) (X n)) id) 2 μ :=
      memLp_finset_sum Finset.univ fun v _ ↦
        (memLp_arrival (hX n) (a n) (b n) (m n) (s n) v).const_mul (w n v)
    rw [← variance_cohort_mean (hX n) (hI n) (a n) (w n) (b n) (m n) (s n),
      integral_sq_sub_eq hId]
    exact le_add_of_nonneg_right (sq_nonneg _)

end AdditiveLimit

end SecondBloom
