import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.CDF
import Mathlib.Tactic

/-! Clipped-mean bridge for random probability profiles. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SecondBloom.Analytic

def clip (r x : ℝ) : ℝ := max (-r) (min r x)
def sqTail (r : ℝ) : ℝ → ℝ := {x | r < |x|}.indicator (fun x => x ^ 2)
def centroid (p : Measure ℝ) : ℝ := ∫ x, x ∂p
def clippedCentroid (r : ℝ) (p : Measure ℝ) : ℝ := ∫ x, clip r x ∂p
def tailMoment (r : ℝ) (p : Measure ℝ) : ℝ := ∫ x, sqTail r x ∂p

lemma continuous_clip (r : ℝ) : Continuous (clip r) := by
  unfold clip
  fun_prop

lemma abs_clip_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |clip r x| ≤ r := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma integrable_clip (r : ℝ) (p : Measure ℝ) [IsFiniteMeasure p] (hr : 0 ≤ r) :
    Integrable (clip r) p := by
  refine (integrable_const r).mono' (continuous_clip r).aestronglyMeasurable (.of_forall fun x => ?_)
  simpa only [Real.norm_eq_abs] using abs_clip_le hr x

lemma abs_clippedCentroid_le {r : ℝ} (hr : 0 ≤ r) (p : Measure ℝ)
    [IsProbabilityMeasure p] : |clippedCentroid r p| ≤ r := by
  unfold clippedCentroid
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono (integrable_clip r p hr).norm
    (integrable_const (μ := p) r) (fun x => by simpa only [Real.norm_eq_abs] using abs_clip_le hr x)
  simpa [integral_const, probReal_univ] using h

lemma measurable_sqTail (r : ℝ) : Measurable (sqTail r) := by
  apply Measurable.indicator (by fun_prop)
  exact measurableSet_lt measurable_const (continuous_abs.measurable)

lemma sqTail_nonneg (r x : ℝ) : 0 ≤ sqTail r x := by
  by_cases hx : x ∈ {x : ℝ | r < |x|} <;> simp [sqTail, hx, sq_nonneg]

lemma sqTail_le (r x : ℝ) : sqTail r x ≤ x ^ 2 := by
  by_cases hx : x ∈ {x : ℝ | r < |x|} <;> simp [sqTail, hx, sq_nonneg]

lemma integrable_sqTail {p : Measure ℝ} (hs : Integrable (fun x : ℝ => x ^ 2) p) (r : ℝ) :
    Integrable (sqTail r) p := by
  refine hs.mono' (measurable_sqTail r).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sqTail_nonneg r x)]
  exact sqTail_le r x

lemma sq_sub_clip_le_sqTail {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (x - clip r x) ^ 2 ≤ sqTail r x := by
  by_cases hl : x < -r
  · have hm : min r x = x := min_eq_right (by linarith)
    have hmax : max (-r) x = -r := max_eq_left hl.le
    have ht : r < |x| := by rw [abs_of_nonpos (by linarith)]; linarith
    simp only [clip, hm, hmax, sqTail, indicator_of_mem (show x ∈ {x : ℝ | r < |x|} from ht)]
    nlinarith [mul_nonneg hr (show 0 ≤ -x - r by linarith), sq_nonneg r]
  · by_cases hu : r < x
    · have hmax : max (-r) r = r := max_eq_right (by linarith)
      have ht : r < |x| := by rwa [abs_of_nonneg (by linarith)]
      simp only [clip, min_eq_left hu.le, hmax, sqTail,
        indicator_of_mem (show x ∈ {x : ℝ | r < |x|} from ht)]
      nlinarith [mul_nonneg hr (show 0 ≤ x - r by linarith), sq_nonneg r]
    · have hmax : max (-r) x = x := max_eq_right (le_of_not_gt hl)
      simpa [clip, min_eq_right (le_of_not_gt hu), hmax] using sqTail_nonneg r x

lemma integrable_id_of_sq {p : Measure ℝ} [IsFiniteMeasure p]
    (hs : Integrable (fun x : ℝ => x ^ 2) p) : Integrable (fun x : ℝ => x) p := by
  refine (hs.add (integrable_const 1)).mono' measurable_id.aestronglyMeasurable (.of_forall fun x => ?_)
  change ‖x‖ ≤ x ^ 2 + 1
  rw [Real.norm_eq_abs]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; nlinarith [sq_nonneg (x - 1)]
  · rw [abs_of_nonpos (le_of_not_ge hx)]; nlinarith [sq_nonneg (x + 1)]

lemma convexOn_square : ConvexOn ℝ (Set.univ : Set ℝ) (fun x => x ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2
  have he : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [show b = 1 - a by linarith]
    ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

lemma sq_centroid_sub_clipped_le (p : Measure ℝ) [IsProbabilityMeasure p]
    (hs : Integrable (fun x : ℝ => x ^ 2) p) {r : ℝ} (hr : 0 ≤ r) :
    (centroid p - clippedCentroid r p) ^ 2 ≤ tailMoment r p := by
  have hd : Integrable (fun x : ℝ => x - clip r x) p :=
    (integrable_id_of_sq hs).sub (integrable_clip r p hr)
  have ht := integrable_sqTail hs r
  have hd2 : Integrable (fun x : ℝ => (x - clip r x) ^ 2) p := by
    refine ht.mono' ?_ (.of_forall fun x => ?_)
    · exact (continuous_id.sub (continuous_clip r)).aestronglyMeasurable.pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_sub_clip_le_sqTail hr x
  unfold centroid clippedCentroid tailMoment
  rw [← integral_sub (integrable_id_of_sq hs) (integrable_clip r p hr)]
  exact (convexOn_square.map_integral_le (by fun_prop) isClosed_univ
      (.of_forall fun _ => mem_univ _) hd hd2).trans
    (integral_mono hd2 ht (sq_sub_clip_le_sqTail hr))

lemma tailMoment_tendsto_zero (p : Measure ℝ)
    (hs : Integrable (fun x : ℝ => x ^ 2) p) :
    Tendsto (fun k : ℕ => tailMoment (k : ℝ) p) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂p, Tendsto (fun k : ℕ => sqTail (k : ℝ) x) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro x
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with j hj
    have h : |x| ≤ (j : ℝ) := hk.trans (by exact_mod_cast hj)
    exact (indicator_of_notMem (show x ∉ {y : ℝ | (j : ℝ) < |y|} from not_lt.mpr h) _).symm
  have h := tendsto_integral_of_dominated_convergence (μ := p) (f := fun _ => (0 : ℝ))
    (fun x : ℝ => x ^ 2) (fun k => (measurable_sqTail k).aestronglyMeasurable) hs
    (fun k => .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sqTail_nonneg _ _)]
      exact sqTail_le _ _) hlim
  simpa [tailMoment] using h

/-- Bounded convergence in probability for squared differences from a constant. -/
lemma tendsto_integral_sq_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {b C : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hb : ∀ n ω, |f n ω - b| ≤ C)
    (hl : TendstoInMeasure P f atTop (fun _ => b)) :
    Tendsto (fun n => ∫ ω, (f n ω - b) ^ 2 ∂P) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, _, hms⟩ := (hl.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have H := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ))
    (F := fun k ω => (f (ns (ms k)) ω - b) ^ 2)
    (fun _ => C ^ 2) (fun k => ((hf (ns (ms k))).sub aestronglyMeasurable_const).pow 2)
    (integrable_const (C ^ 2)) (fun k => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have ha := abs_le.mp (hb (ns (ms k)) ω)
      nlinarith [mul_nonneg (show 0 ≤ C - (f (ns (ms k)) ω - b) by linarith)
        (show 0 ≤ C + (f (ns (ms k)) ω - b) by linarith)])
    (hms.mono fun _ hx => by simpa [Function.comp_def] using (hx.sub_const b).pow 2)
  simpa [Function.comp_def] using H

/-- If the clipped means converge in probability and the annealed square tails vanish
uniformly, the actual means converge in mean square. -/
theorem meanSquare_centroid_of_weakProfile {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ → Ω → Measure ℝ)
    (q : Measure ℝ) [IsProbabilityMeasure q]
    (hp : ∀ n ω, IsProbabilityMeasure (p n ω))
    (hp2 : ∀ n ω, Integrable (fun x : ℝ => x ^ 2) (p n ω))
    (hq2 : Integrable (fun x : ℝ => x ^ 2) q)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => centroid (p n ω)) P)
    (hc : ∀ (r : ℕ) n, AEStronglyMeasurable (fun ω => clippedCentroid (r : ℝ) (p n ω)) P)
    (ht : ∀ (r : ℕ) n, Integrable (fun ω => tailMoment (r : ℝ) (p n ω)) P)
    (hweak : ∀ r : ℕ, TendstoInMeasure P (fun n ω => clippedCentroid (r : ℝ) (p n ω))
      atTop (fun _ => clippedCentroid (r : ℝ) q))
    (hui : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
      ∀ n, (∫ ω, tailMoment (r : ℝ) (p n ω) ∂P) < ε) :
    Tendsto (fun n => ∫ ω, (centroid (p n ω) - centroid q) ^ 2 ∂P) atTop (𝓝 0) := by
  have htarget := tailMoment_tendsto_zero q hq2
  rw [Metric.tendsto_nhds] at htarget ⊢
  intro ε hε
  have hε' : 0 < ε / 9 := by positivity
  obtain ⟨r, hrP, hrQ⟩ := ((hui (ε / 9) hε').and (htarget (ε / 9) hε')).exists
  have hr : (0 : ℝ) ≤ (r : ℝ) := by positivity
  let b := clippedCentroid (r : ℝ) q
  let f := fun n ω => clippedCentroid (r : ℝ) (p n ω)
  have hfBound (n : ℕ) (ω : Ω) : |f n ω - b| ≤ 2 * (r : ℝ) := by
    letI := hp n ω
    calc
      |f n ω - b| ≤ |f n ω| + |b| := abs_sub _ _
      _ ≤ 2 * (r : ℝ) := by
        have h₁ := abs_clippedCentroid_le hr (p n ω)
        have h₂ := abs_clippedCentroid_le hr q
        change |f n ω| ≤ (r : ℝ) at h₁
        change |b| ≤ (r : ℝ) at h₂
        linarith
  have hclipLim := tendsto_integral_sq_of_tendstoInMeasure (P := P) (f := f) (b := b)
    (C := 2 * (r : ℝ)) (hc r) hfBound (hweak r)
  rw [Metric.tendsto_nhds] at hclipLim
  filter_upwards [hclipLim (ε / 9) hε'] with n hn
  let T := fun ω => tailMoment (r : ℝ) (p n ω)
  let c := tailMoment (r : ℝ) q
  let U := fun ω => (f n ω - b) ^ 2
  let M := fun ω => (centroid (p n ω) - centroid q) ^ 2
  have hinU : Integrable U P := by
    refine (integrable_const ((2 * (r : ℝ)) ^ 2)).mono'
      (((hc r n).sub aestronglyMeasurable_const).pow 2) (.of_forall fun ω => ?_)
    change ‖(f n ω - b) ^ 2‖ ≤ (2 * (r : ℝ)) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h₁ := abs_le.mp (hfBound n ω)
    nlinarith [mul_nonneg (show 0 ≤ 2 * (r : ℝ) - (f n ω - b) by linarith)
      (show 0 ≤ 2 * (r : ℝ) + (f n ω - b) by linarith)]
  have hpoint (ω : Ω) : M ω ≤ 3 * (T ω + U ω + c) := by
    letI := hp n ω
    have ha := sq_centroid_sub_clipped_le (p n ω) (hp2 n ω) hr
    have hc' := sq_centroid_sub_clipped_le q hq2 hr
    change (centroid (p n ω) - f n ω) ^ 2 ≤ T ω at ha
    change (centroid q - b) ^ 2 ≤ c at hc'
    change (centroid (p n ω) - centroid q) ^ 2 ≤ 3 * (T ω + (f n ω - b) ^ 2 + c)
    nlinarith [sq_nonneg (centroid (p n ω) - f n ω - (f n ω - b)),
      sq_nonneg (centroid (p n ω) - f n ω - (b - centroid q)),
      sq_nonneg (f n ω - b - (b - centroid q))]
  have hB : Integrable (fun ω => 3 * (T ω + U ω + c)) P :=
    (((ht r n).add hinU).add (integrable_const c)).const_mul 3
  have hM : Integrable M P := by
    refine hB.mono' (((hm n).sub aestronglyMeasurable_const).pow 2) (.of_forall fun ω => ?_)
    change ‖(centroid (p n ω) - centroid q) ^ 2‖ ≤ 3 * (T ω + U ω + c)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint ω
  have hT : Integrable T P := ht r n
  have hTU : Integrable (fun ω => T ω + U ω) P := hT.add hinU
  have hineq := integral_mono hM hB hpoint
  rw [integral_const_mul, integral_add hTU (integrable_const c),
    integral_add hT hinU, integral_const, probReal_univ, one_smul] at hineq
  change dist (∫ ω, M ω ∂P) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hn' : (∫ ω, U ω ∂P) < ε / 9 := lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hn)
  have hq' : c < ε / 9 := lt_of_le_of_lt (le_abs_self _) (by simpa [c, Real.dist_eq] using hrQ)
  exact lt_of_le_of_lt hineq (by linarith [hrP n])

open ProbabilityTheory

/-- Layer cake for the shifted clip, using strict tails to accommodate atoms. -/
lemma clippedCentroid_eq_setIntegral_cdf (p : Measure ℝ) [IsProbabilityMeasure p]
    {r : ℝ} (hr : 0 ≤ r) :
    clippedCentroid r p + r = ∫ t in Ioo 0 (2 * r), (1 - cdf p (t - r)) := by
  let f := fun x => clip r x + r
  have hf : Integrable f p := (integrable_clip r p hr).add (integrable_const r)
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    have h := (abs_le.mp (abs_clip_le hr x)).1
    dsimp [f]
    linarith
  have hf2 : ∀ x, f x ≤ 2 * r := fun x => by
    have h := (abs_le.mp (abs_clip_le hr x)).2
    dsimp [f]
    linarith
  have hcut : ∀ t ∈ Ioo 0 (2 * r), {x | t < f x} = Ioi (t - r) := by
    intro t ht
    ext x
    change t < f x ↔ t - r < x
    have h₁ : ¬ (t - r < -r) := by linarith [ht.1]
    have h₂ : t - r < r := by linarith [ht.2]
    rw [show f x = clip r x + r from rfl, ← sub_lt_iff_lt_add, clip, lt_max_iff, lt_min_iff]
    simp [h₁, h₂]
  calc
    clippedCentroid r p + r = ∫ x, f x ∂p := by
      dsimp [f, clippedCentroid]
      rw [integral_add (integrable_clip r p hr) (integrable_const r), integral_const,
        probReal_univ, one_smul]
    _ = ∫ t in Ioi 0, p.real {x | t < f x} := hf.integral_eq_integral_meas_lt (.of_forall hf0)
    _ = ∫ t in Ioo 0 (2 * r), p.real {x | t < f x} := by
      apply setIntegral_eq_of_subset_of_ae_diff_eq_zero nullMeasurableSet_Ioi Ioo_subset_Ioi_self
      apply Eventually.of_forall
      intro t ht
      have h2r : 2 * r ≤ t := by
        have ht0 : 0 < t := ht.1
        by_contra! h
        exact ht.2 ⟨ht0, h⟩
      have he : {x | t < f x} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun x => not_lt_of_ge ((hf2 x).trans h2r)
      simp [he]
    _ = ∫ t in Ioo 0 (2 * r), (1 - cdf p (t - r)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change p.real {x | t < f x} = 1 - cdf p (t - r)
      rw [hcut t ht, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

/-- Deterministic CDF control implies control of clipped means, with quantitative factor 2r. -/
lemma abs_clippedCentroid_sub_le_cdf (p q : Measure ℝ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {r d : ℝ} (hr : 0 ≤ r)
    (h : ∀ t, |cdf p t - cdf q t| ≤ d) :
    |clippedCentroid r p - clippedCentroid r q| ≤ 2 * r * d := by
  let s := Ioo (0 : ℝ) (2 * r)
  let a := fun t : ℝ => 1 - cdf p (t - r)
  let b := fun t : ℝ => 1 - cdf q (t - r)
  have hlen : volume s < ⊤ := by
    rw [show s = Ioo 0 (2 * r) from rfl, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hV : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hlen⟩
  letI := hV
  have intAux (μ : Measure ℝ) : IntegrableOn (fun t : ℝ => 1 - cdf μ (t - r)) s := by
    refine (integrable_const (μ := volume.restrict s) (1 : ℝ)).mono' ?_ (.of_forall ?_)
    · exact (measurable_const.sub ((cdf μ).mono.measurable.comp (by fun_prop))).aestronglyMeasurable
    · intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
      linarith [cdf_nonneg μ (t - r)]
  have he : clippedCentroid r p - clippedCentroid r q = ∫ t in s, a t - b t := by
    have ha : Integrable a (volume.restrict s) := intAux p
    have hb : Integrable b (volume.restrict s) := intAux q
    rw [integral_sub ha hb]
    change clippedCentroid r p - clippedCentroid r q =
      (∫ t in Ioo 0 (2 * r), 1 - cdf p (t - r)) - (∫ t in Ioo 0 (2 * r), 1 - cdf q (t - r))
    rw [← clippedCentroid_eq_setIntegral_cdf p hr, ← clippedCentroid_eq_setIntegral_cdf q hr]
    ring
  rw [he, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ s, ‖a t - b t‖ ≤ d := by
    intro t _
    rw [Real.norm_eq_abs]
    change |1 - cdf p (t - r) - (1 - cdf q (t - r))| ≤ d
    rw [show 1 - cdf p (t - r) - (1 - cdf q (t - r)) = -(cdf p (t - r) - cdf q (t - r)) by ring,
      abs_neg]
    exact h (t - r)
  have hvol : volume.real s = 2 * r := by
    simp [s, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal, hr]
  rw [mul_comm]
  simpa only [hvol] using norm_setIntegral_le_of_norm_le_const hlen hbound

/-- Kolmogorov distance between two probability profiles. -/
def cdfGap (p q : Measure ℝ) : ℝ := sSup (range (fun t : ℝ => |cdf p t - cdf q t|))

lemma cdfPoint_le_gap (p q : Measure ℝ) (t : ℝ) : |cdf p t - cdf q t| ≤ cdfGap p q := by
  apply le_csSup _ (mem_range_self t)
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact abs_le.mpr ⟨by linarith [cdf_nonneg p x, cdf_le_one q x],
    by linarith [cdf_le_one p x, cdf_nonneg q x]⟩

lemma cdfGap_nonneg (p q : Measure ℝ) : 0 ≤ cdfGap p q :=
  (abs_nonneg _).trans (cdfPoint_le_gap p q 0)

lemma clippedCentroid_tendstoInMeasure_of_cdfGap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ → Ω → Measure ℝ} {q : Measure ℝ} [IsProbabilityMeasure q]
    (hp : ∀ n ω, IsProbabilityMeasure (p n ω))
    (hCDF : TendstoInMeasure P (fun n ω => cdfGap (p n ω) q) atTop (fun _ => 0))
    {r : ℝ} (hr : 0 ≤ r) : TendstoInMeasure P
      (fun n ω => clippedCentroid r (p n ω)) atTop (fun _ => clippedCentroid r q) := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  let K := 2 * r + 1
  have hK : 0 < K := by dsimp [K]; linarith
  have hupper := tendstoInMeasure_iff_norm.mp hCDF (ε / K) (div_pos hε hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => zero_le _) (fun n => measure_mono ?_)
  intro ω hω
  letI := hp n ω
  let d := cdfGap (p n ω) q
  have hd : 0 ≤ d := cdfGap_nonneg _ _
  change ε ≤ ‖clippedCentroid r (p n ω) - clippedCentroid r q‖ at hω
  change ε / K ≤ ‖d - 0‖
  rw [Real.norm_eq_abs] at hω ⊢
  rw [sub_zero, abs_of_nonneg hd]
  apply (div_le_iff₀ hK).mpr
  have hb := abs_clippedCentroid_sub_le_cdf (p n ω) q hr (cdfPoint_le_gap (p n ω) q)
  have hTwoK : 2 * r ≤ K := by change 2 * r ≤ 2 * r + 1; linarith
  rw [mul_comm d K]
  exact hω.trans (hb.trans (mul_le_mul_of_nonneg_right hTwoK hd))

/-- Uniform CDF convergence in probability, plus annealed uniform integrability of
squared times, forces mean-square convergence of the random profile centroid. -/
theorem meanSquare_centroid_of_cdfGap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ → Ω → Measure ℝ)
    (q : Measure ℝ) [IsProbabilityMeasure q]
    (hp : ∀ n ω, IsProbabilityMeasure (p n ω))
    (hp2 : ∀ n ω, Integrable (fun x : ℝ => x ^ 2) (p n ω))
    (hq2 : Integrable (fun x : ℝ => x ^ 2) q)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => centroid (p n ω)) P)
    (hc : ∀ (r : ℕ) n, AEStronglyMeasurable (fun ω => clippedCentroid (r : ℝ) (p n ω)) P)
    (ht : ∀ (r : ℕ) n, Integrable (fun ω => tailMoment (r : ℝ) (p n ω)) P)
    (hCDF : TendstoInMeasure P (fun n ω => cdfGap (p n ω) q) atTop (fun _ => 0))
    (hui : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop,
      ∀ n, (∫ ω, tailMoment (r : ℝ) (p n ω) ∂P) < ε) :
    Tendsto (fun n => ∫ ω, (centroid (p n ω) - centroid q) ^ 2 ∂P) atTop (𝓝 0) :=
  meanSquare_centroid_of_weakProfile P p q hp hp2 hq2 hm hc ht
    (fun _ => clippedCentroid_tendstoInMeasure_of_cdfGap hp hCDF (by positivity)) hui

end SecondBloom.Analytic
