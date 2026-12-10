import SBM.KilledHeatComparison
import SBM.BackwardAbsorptionEnvelope

open MeasureTheory Set Filter
open scoped ContDiff

namespace SBM

open private heatFlow_sub from SBM.KilledHeatComparison
open private quadraticAbsorptionMap_eq_mildHeat from SBM.QuadraticAbsorptionPositive

/-- A nonnegative quadratic absorption evolution from a datum bounded
by q stays below the spatially constant reciprocal solution. -/
theorem quadraticAbsorption_le_reciprocal {f : ℝ → ℝ} (hf : Measurable f)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) {T q M : ℝ} (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hF : ∀ x, f x ∈ Icc 0 q)
    (hU : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ), u p ∈ Icc 0 M)
    (hMild : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u 0 p.1 p.2) :
    ∀ s ∈ Icc 0 T, ∀ x, u (s, x) ≤ q / (1 + q * s / 2) := by
  let w (s : ℝ) := q / (1 + q * s / 2)
  let W (p : ℝ × ℝ) := w p.1
  let R := max M q + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (hq.trans (le_max_right _ _)) zero_lt_one
  have hMq : M ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hqR : q ≤ R := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hwDen (s : ℝ) (hs : 0 ≤ s) : 1 ≤ 1 + q * s / 2 := by
    have he := mul_nonneg hq hs
    linarith
  have hw (s : ℝ) (hs : 0 ≤ s) : w s ∈ Icc 0 q :=
    ⟨div_nonneg hq (zero_le_one.trans (hwDen s hs)), div_le_self hq (hwDen s hs)⟩
  have hwm : Measurable w :=
    measurable_const.div (measurable_const.add ((measurable_const.mul measurable_id).div_const _))
  have hWm : Measurable W := hwm.comp measurable_fst
  have hwDeriv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt w (-(1 / 2 : ℝ) * (w s) ^ 2) s := by
    have h := (((hasDerivAt_id s).const_mul q).div_const 2).const_add 1
    have hd := (hasDerivAt_const s q).div h ((zero_lt_one.trans_le (hwDen s hs)).ne')
    convert hd using 1
    unfold w
    simp only [id_eq, mul_one, zero_mul, zero_sub, div_pow]
    ring
  have hWmild (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) :
      W (s, x) = quadraticAbsorptionMap (fun _ => q) W 0 s x := by
    have hDenC : Continuous (fun r : ℝ => 1 + q * r / 2) := by fun_prop
    have hwC : ContinuousOn w (Icc 0 s) := continuousOn_const.div hDenC.continuousOn
      (fun r hr => (zero_lt_one.trans_le (hwDen r hr.1)).ne')
    have hi : IntervalIntegrable (fun r => -(1 / 2 : ℝ) * (w r) ^ 2) volume 0 s :=
      (continuousOn_const.mul (hwC.pow _)).intervalIntegrable_of_Icc hs.1
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hwDeriv r
      (show 0 ≤ r from (show r ∈ Icc 0 s by simpa only [uIcc_of_le hs.1] using hr).1)) hi
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hs.1,
      integral_Ioc_eq_integral_Ioo] at hInt
    simp only [quadraticAbsorptionMap, heatFlow_const, heatDuhamel, W]
    have hw0 : w 0 = q := by simp [w]
    rw [hw0] at hInt
    linarith
  let V (p : ℝ × ℝ) := W p - u p
  let c (p : ℝ × ℝ) := (W p + u p) / 2
  let g (p : ℝ × ℝ) := -(c p * V p)
  have hV : Measurable V := hWm.sub hu
  have hg : Measurable g := (((hWm.add hu).div_const _).mul hV).neg
  have hFabs (x : ℝ) : |f x| ≤ q := (abs_of_nonneg (hF x).1).trans_le (hF x).2
  have hDiff (x : ℝ) : 0 ≤ q - f x := sub_nonneg.mpr (hF x).2
  have hDiffB (x : ℝ) : |q - f x| ≤ q :=
    (abs_of_nonneg (hDiff x)).trans_le (sub_le_self _ (hF x).1)
  have hB (r : ℝ) (hr : r ∈ Icc 0 T) (x : ℝ) : |V (r, x)| ≤ 2 * R := by
    have hV₀ := hU (r, x) ⟨hr, mem_univ _⟩
    have hW₀ := hw r hr.1
    rw [abs_le]
    constructor <;> dsimp only [V, W] <;> linarith [hV₀.1, hV₀.2, hW₀.1, hW₀.2, hqR, hMq, hR.le]
  have hCB (r : ℝ) (hr : r ∈ Ioo 0 T) (x : ℝ) : c (r, x) ∈ Icc 0 R := by
    have hV₀ := hU (r, x) ⟨Ioo_subset_Icc_self hr, mem_univ _⟩
    have hW₀ := hw r hr.1.le
    constructor <;> dsimp only [c, W] <;> linarith [hV₀.1, hV₀.2, hW₀.1, hW₀.2, hqR, hMq]
  have hEq (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) :
      V (s, x) = heatFlow (fun y => q - f y) s x + heatDuhamel g 0 s x := by
    have he : g = fun p => -(1 / 2 : ℝ) * (W p ^ 2 - u p ^ 2) := by
      funext p
      unfold g c V
      ring
    have hWB (r : ℝ) (hr : r ∈ Ioo 0 s) (x : ℝ) : |W (r, x) ^ 2| ≤ R ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hw r hr.1.le).1 ((hw r hr.1.le).2.trans hqR) 2
    have hUB (r : ℝ) (hr : r ∈ Ioo 0 s) (x : ℝ) : |u (r, x) ^ 2| ≤ R ^ 2 := by
      have hloc := hU (r, x) ⟨⟨hr.1.le, hr.2.le.trans hs.2⟩, mem_univ _⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hloc.1 (hloc.2.trans hMq) 2
    unfold V
    rw [hWmild s hs x, hMild (s, x) ⟨hs, mem_univ _⟩, he,
      heatFlow_sub measurable_const hf (fun _ => (abs_of_nonneg hq).trans_le le_rfl) hFabs,
      heatDuhamel_const_mul, heatDuhamel_sub_bounded (hWm.pow_const 2) (hu.pow_const 2) hWB hUB]
    unfold quadraticAbsorptionMap
    simp only [sub_zero]
    ring
  have hgB (r : ℝ) (hr : r ∈ Ioo 0 T) (x : ℝ) : |g (r, x)| ≤ R * (2 * R) := by
    unfold g
    rw [abs_neg, abs_mul, abs_of_nonneg (hCB r hr x).1]
    exact mul_le_mul (hCB r hr x).2 (hB r (Ioo_subset_Icc_self hr) x) (abs_nonneg _) hR.le
  have hSmall : R * ((1 - Real.exp (R * (0 - T))) / R) < 1 := by
    calc
      _ = 1 - Real.exp (R * (0 - T)) := by field_simp
      _ < 1 := by linarith [Real.exp_pos (R * (0 - T))]
  have hp := mildHeat_nonneg_of_dampedKilling (c := c) (measurable_const.sub hf) hDiff hV hg
    hT hR hR.le (by positivity) hSmall hDiffB hB hgB
    (fun s hs x => by simpa only [sub_zero] using hEq s hs x)
    (fun r hr x => ⟨sub_nonneg.mpr (hCB r hr x).2, sub_le_self _ (hCB r hr x).1⟩)
    (fun _ _ _ => le_rfl)
  exact fun s hs x => sub_nonneg.mp (hp s hs x)

/-- A smooth terminal datum supplies the actual closed-slab absorption
test with separate amplitude and mass bounds. -/
theorem exists_critical_backward_absorption_test_of_mass
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) {q T M₀ : ℝ}
    (hq : 0 ≤ q) (hT : 0 ≤ T) (hfB : ∀ x, f x ∈ Icc 0 q) (hfI : (∫ x, f x) ≤ M₀) :
    ∃ u : ℝ × ℝ → ℝ, ∃ D : ℝ → ℝ,
      Measurable u ∧ Integrable D ∧
      (∀ p ∈ Ici 0 ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u 0 p.1 p.2) ∧
      BackwardAbsorptionLogLaplaceTest f (backwardAbsorptionTest T u) T q ∧
      ∀ s ∈ Icc 0 T, ((∫ x, backwardAbsorptionTest T u (s, x)) ≤ M₀) ∧
        ∀ x, backwardAbsorptionTest T u (s, x) ≤ D x ∧
          backwardAbsorptionTest T u (s, x) ≤ q / (1 + q * (T - s) / 2) := by
  obtain ⟨M, _, u, hu, huM, hTest, _⟩ :=
    exists_smoothBackwardLogLaplaceTest hf hfC (fun x => (hfB x).1) hT
  obtain ⟨C, hC, hEnv⟩ := exists_heatFlow_compact_exp_envelope hf.continuous hfC hT
  let D (x : ℝ) := C * Real.exp (-|x|)
  have hD : Integrable D := integrable_exp_neg_abs_real.const_mul _
  have hUB := quadraticAbsorption_le_reciprocal hf.continuous.measurable hu hT hq hfB
    (fun p hp => (huM p ⟨hp.1.1, hp.2⟩).1) (fun p hp => (huM p ⟨hp.1.1, hp.2⟩).2)
  have hPos (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : 0 ≤ u (T - s, x) :=
    (huM (T - s, x) ⟨mem_Ici.mpr (sub_nonneg.mpr hs.2), mem_univ _⟩).1.1
  have hBound (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) :
      u (T - s, x) ≤ q / (1 + q * (T - s) / 2) :=
    hUB (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩ x
  have hB (p : ℝ × ℝ) (hp : p ∈ Icc 0 T ×ˢ (univ : Set ℝ)) :
      backwardAbsorptionTest T u p ∈ Icc 0 q := by
    constructor
    · exact hPos p.1 hp.1 p.2
    · exact (hBound p.1 hp.1 p.2).trans
        (div_le_self hq (le_add_of_nonneg_right
          (div_nonneg (mul_nonneg hq (sub_nonneg.mpr hp.1.2)) (by norm_num))))
  refine ⟨u, D, hu, hD, (fun p hp => (huM p hp).2),
    ⟨hTest.terminal, hB, hTest.spatial, hTest.time, hTest.restart, hTest.time_bound⟩, ?_⟩
  intro s hs
  have hS : T - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have hFree (x : ℝ) : u (T - s, x) ≤ heatFlow f (T - s) x :=
    ((huM (T - s, x) ⟨mem_Ici.mpr hS.1, mem_univ _⟩).2).le.trans
      (by simpa only [sub_zero] using quadraticAbsorptionMap_le_heatFlow f u 0 (T - s) x)
  have hf' := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hfC
  have hFI := integrable_heatFlow_L1 hf' (T - s)
  have hGI : Integrable (fun x => u (T - s, x)) := by
    refine hFI.mono' (hu.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (hPos s hs x)).trans_le (hFree x)
  constructor
  · exact (integral_mono hGI hFI hFree).trans ((integral_heatFlow_eq hf' (T - s)).trans_le hfI)
  · intro x
    exact ⟨(hFree x).trans ((le_abs_self _).trans (by simpa only [sub_zero] using hEnv _ hS x)),
      hBound s hs x⟩

/-- A smooth terminal datum bounded by q and of mass at most 2q
supplies the actual closed-slab absorption test and all deterministic
bounds in the weighted critical evolution. -/
theorem exists_critical_backward_absorption_test
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) {q T : ℝ}
    (hq : 0 ≤ q) (hT : 0 ≤ T) (hfB : ∀ x, f x ∈ Icc 0 q) (hfI : (∫ x, f x) ≤ 2 * q) :
    ∃ u : ℝ × ℝ → ℝ, ∃ D : ℝ → ℝ,
      Measurable u ∧ Integrable D ∧
      (∀ p ∈ Ici 0 ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u 0 p.1 p.2) ∧
      BackwardAbsorptionLogLaplaceTest f (backwardAbsorptionTest T u) T q ∧
      ∀ s ∈ Icc 0 T, ((∫ x, backwardAbsorptionTest T u (s, x)) ≤ 2 * q) ∧
        ∀ x, backwardAbsorptionTest T u (s, x) ≤ D x ∧
          backwardAbsorptionTest T u (s, x) ≤ q / (1 + q * (T - s) / 2) :=
  exists_critical_backward_absorption_test_of_mass hf hfC hq hT hfB hfI


end SBM
