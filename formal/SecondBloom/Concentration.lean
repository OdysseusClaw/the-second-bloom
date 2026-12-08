import SecondBloom.Additive

/-!
# Concentration from positive test covariance

The hypothesis is stated on the observables of a weighted profile. The finite
polarization theorem does not assume a path geometry or a particular limit law.
-/

open scoped BigOperators ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace SecondBloom

variable {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Monotone, square-integrable profile tests have nonnegative covariance. -/
def AssociatedProfile (w : V → ℝ) (Y : V → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ g h : ℝ → ℝ, Monotone g → Monotone h →
    MemLp (testAverage w Y g) 2 μ → MemLp (testAverage w Y h) 2 μ →
    0 ≤ cov[testAverage w Y g, testAverage w Y h; μ]

/-- Polarization of two observable test means. Only the indicated one-sided
covariance hypothesis is needed. -/
theorem variance_le_of_cross_covariance {P Q : Ω → ℝ}
    (hP : MemLp P 2 μ) (hQ : MemLp Q 2 μ) (h : 0 ≤ cov[P + Q, P - Q; μ]) :
    Var[Q; μ] ≤ Var[P; μ] := by
  rw [covariance_add_left hP hQ (hP.sub hQ), covariance_sub_right hP hP hQ,
    covariance_sub_right hQ hP hQ, covariance_comm Q P,
    covariance_self hP.aemeasurable, covariance_self hQ.aemeasurable] at h
  linarith

omit [MeasurableSpace Ω] in
private theorem testAverage_affine (w : V → ℝ) (Y : V → Ω → ℝ)
    (L : ℝ) (f : ℝ → ℝ) :
    testAverage w Y (fun x ↦ L * x + f x) =
        (fun ω ↦ L * testAverage w Y id ω) + testAverage w Y f ∧
    testAverage w Y (fun x ↦ L * x - f x) =
        (fun ω ↦ L * testAverage w Y id ω) - testAverage w Y f := by
  constructor <;> funext ω <;> simp only [testAverage, Pi.add_apply, Pi.sub_apply, id_eq,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  all_goals
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Any Lipschitz test of an associated profile has fluctuations controlled by its
centroid variance. The Lipschitz constant is supplied in its real-valued form. -/
theorem variance_testAverage_le (w : V → ℝ) (Y : V → Ω → ℝ) (f : ℝ → ℝ)
    (hA : AssociatedProfile w Y μ) (L : ℝ)
    (hL : ∀ x y : ℝ, |f y - f x| ≤ L * |y - x|)
    (hId : MemLp (testAverage w Y id) 2 μ) (hf : MemLp (testAverage w Y f) 2 μ) :
    Var[testAverage w Y f; μ] ≤ L ^ 2 * Var[testAverage w Y id; μ] := by
  have hM : Monotone (fun x ↦ L * x + f x) ∧ Monotone (fun x ↦ L * x - f x) := by
    constructor <;> intro x y hxy
    · have h := neg_abs_le (f y - f x)
      have h' := hL x y
      rw [abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub] at h'
      dsimp
      linarith
    · have h := le_abs_self (f y - f x)
      have h' := hL x y
      rw [abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub] at h'
      dsimp
      linarith
  obtain ⟨hadd, hsub⟩ := testAverage_affine w Y L f
  have hScaled := hId.const_mul L
  have h := hA _ _ hM.1 hM.2 (hadd ▸ hScaled.add hf) (hsub ▸ hScaled.sub hf)
  rw [hadd, hsub] at h
  simpa only [variance_const_mul] using variance_le_of_cross_covariance hScaled hf h

/-- The bound is specifically in terms of the additive overlap, not an unnamed variance
sequence. The association premise is explicit. -/
theorem variance_additive_testAverage_le {E : Type*} [Fintype E] {X : E → Ω → ℝ}
    (hX : ∀ e, MemLp (X e) 2 μ)
    (hI : Pairwise fun e k ↦ IndepFun (X e) (X k) μ)
    (a : V → E → ℝ) (w b : V → ℝ) (m s : ℝ) (f : ℝ → ℝ)
    (hA : AssociatedProfile w (arrival a b m s X) μ) (L : ℝ)
    (hL : ∀ x y : ℝ, |f y - f x| ≤ L * |y - x|)
    (hf : MemLp (testAverage w (arrival a b m s X) f) 2 μ) :
    Var[testAverage w (arrival a b m s X) f; μ] ≤
      L ^ 2 * overlap a w s (fun e ↦ Var[X e; μ]) := by
  have hId : MemLp (testAverage w (arrival a b m s X) id) 2 μ :=
    memLp_finset_sum Finset.univ fun v _ ↦ (memLp_arrival hX a b m s v).const_mul (w v)
  rw [← variance_cohort_mean hX hI a w b m s]
  exact variance_testAverage_le w _ f hA L hL hId hf

end SecondBloom
