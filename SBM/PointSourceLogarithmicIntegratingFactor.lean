import SBM.HeatFlowLogarithmicConjugation
import SBM.HeatTimeIntegratingFactor

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- The actual finite/infinite difference obeys the logarithmic mild
equation after the integrating factor (e^{kappa r}). The new bonus
is exactly (kappa-A_r), where (A_r) is the rescaled average killing. -/
theorem pointSource_difference_logarithmic_integratingFactor {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    {q : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    {l r : ℝ} (hlr : l < r) (κ x : ℝ) :
    let U := infinitePointSource F
    let W := fun p => U p - v p
    let h (t y : ℝ) := Real.exp (κ * t) * logarithmicHeatProfile W (Real.exp t) y
    let A (t y : ℝ) := Real.exp t * ((U (Real.exp t, Real.sqrt (Real.exp t) * y) +
      v (Real.exp t, Real.sqrt (Real.exp t) * y)) / 2)
    h r x = (∫ y, freeOUReferenceKernel (r - l) x y * h l y ∂pointSourceStandardGaussian) +
      ∫ t in Ioo l r, ∫ y, freeOUReferenceKernel (r - t) x y * ((κ - A t y) * h t y)
        ∂pointSourceStandardGaussian := by
  let U := infinitePointSource F
  let W := fun p => U p - v p
  let A := fun p => (U p + v p) / 2
  let g := fun p => -(A p * W p)
  let a := Real.exp l
  let s := Real.exp r
  have ha : 0 < a := Real.exp_pos l
  have has : a < s := Real.exp_lt_exp.mpr hlr
  let E (z : ℝ) := Real.exp (κ * Real.log z)
  let L (z : ℝ) := E z * (κ / z)
  have hE : Measurable E := ((Real.measurable_log.const_mul κ).exp)
  have hL : Measurable L := hE.mul (measurable_const.div measurable_id)
  have hd (z : ℝ) (hz : z ∈ Icc a s) : HasDerivAt E (L z) z := by
    have hz₀ : 0 < z := ha.trans_le hz.1
    simpa only [E, L, div_eq_mul_inv, inv_mul_eq_div] using
      (((Real.hasDerivAt_log hz₀.ne').const_mul κ).exp)
  have hcE : ContinuousOn E (Icc a s) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hcL : ContinuousOn L (Icc a s) :=
    hcE.mul (continuousOn_const.div continuousOn_id (fun z hz => (ha.trans_le hz.1).ne'))
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hcE
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcL
  have hP₀ : 0 ≤ P := (norm_nonneg (E a)).trans (hP a ⟨le_rfl, has.le⟩)
  have hQ₀ : 0 ≤ Q := (norm_nonneg (L a)).trans (hQ a ⟨le_rfl, has.le⟩)
  have hU : Measurable U :=
    (hF.measurable.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst))).div
      measurable_fst
  have hW : Measurable W := hU.sub hv.1
  have hA : Measurable A := (hU.add hv.1).div_const _
  have hg : Measurable g := (hA.mul hW).neg
  let M := B / a
  have hh (z : ℝ) (hz : a ≤ z) (y : ℝ) :
      W (z, y) ∈ Icc 0 M ∧ A (z, y) ∈ Icc 0 M := by
    have hz₀ := ha.trans_le hz
    have hU₀ : 0 ≤ U (z, y) := div_nonneg (hFB _).1 hz₀.le
    have hV := (hv.2.1 z hz₀ y).1
    have hle := finitePointSource_le_infinite hconv hq hv hz₀ y
    have hU₁ : U (z, y) ≤ M :=
      (div_le_div_of_nonneg_right (hFB _).2 hz₀.le).trans
        (div_le_div_of_nonneg_left ((hFB 0).1.trans (hFB 0).2) ha hz)
    refine ⟨⟨sub_nonneg.mpr hle, (sub_le_self _ hV).trans hU₁⟩, ?_⟩
    constructor
    · exact div_nonneg (add_nonneg hU₀ hV) (by norm_num)
    · change (U (z, y) + v (z, y)) / 2 ≤ M
      linarith
  have hEq (z : ℝ) (hz : z ∈ Icc a s) (y : ℝ) :
      W (z, y) = heatFlow (fun w => W (a, w)) (z - a) y + heatDuhamel g a z y := by
    rcases eq_or_lt_of_le hz.1 with h | h
    · subst z
      simp [heatFlow, heatDuhamel, g]
    have hh' := pointSource_difference_linear_mild hF hFB hconv hq hv ha h y
    change W (z, y) = heatFlow (fun w => W (a, w)) (z - a) y -
      heatDuhamel (fun p => A p * W p) a z y at hh'
    rw [hh', show heatDuhamel g a z y = -(1 : ℝ) * heatDuhamel (fun p => A p * W p) a z y by
      simpa only [neg_one_mul, g] using
        (heatDuhamel_const_mul (fun p => A p * W p) (-1) a z y)]
    ring
  have hmul := mildHeat_time_integratingFactor
    (hW.comp (measurable_const.prodMk measurable_id)) hg hW hE hL has.le
    (N := M ^ 2) (B := M) (M := M) (sq_nonneg _) hP₀ hQ₀
    (fun y => by
      change |W (a, y)| ≤ M
      rw [abs_of_nonneg (hh a le_rfl y).1.1]
      exact (hh a le_rfl y).1.2)
    (fun z hz y => by
      change |-(A (z, y) * W (z, y))| ≤ _
      have h := hh z hz.1.le y
      rw [abs_neg, abs_of_nonneg (mul_nonneg h.2.1 h.1.1), pow_two]
      exact mul_le_mul h.2.2 h.1.2 h.1.1 (h.2.1.trans h.2.2))
    (fun z hz y => by
      rw [abs_of_nonneg (hh z hz.1 y).1.1]
      exact (hh z hz.1 y).1.2)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hP z ⟨hz.1.le, hz.2.le⟩)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hQ z ⟨hz.1.le, hz.2.le⟩) hcL hd hEq
    (Real.sqrt s * x)
  let J (p : ℝ × ℝ) := L p.1 * W p + E p.1 * g p
  change E s * W (s, Real.sqrt s * x) =
    heatFlow (fun y => E a * W (a, y)) (s - a) (Real.sqrt s * x) + heatDuhamel J a s (Real.sqrt s * x) at hmul
  have hleft : E s * logarithmicHeatProfile W s x =
      Real.sqrt s * (E s * W (s, Real.sqrt s * x)) / heatKernel 1 x := by
    unfold logarithmicHeatProfile
    ring
  change Real.exp (κ * r) * logarithmicHeatProfile W s x = _
  rw [show Real.exp (κ * r) = E s by simp [E, s], hleft, hmul, mul_add, add_div,
    heatFlow_logarithmic_conjugation _ ha has, heatDuhamel_logarithmic_conjugation J ha has]
  have hla : Real.log a = l := Real.log_exp l
  have hls : Real.log s = r := Real.log_exp r
  rw [hla, hls]
  congr 1
  · apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change _ = freeOUReferenceKernel (r - l) x y * (Real.exp (κ * l) * logarithmicHeatProfile W a y)
      rw [show Real.exp (κ * l) = E a by simp [E, a]]
      unfold logarithmicHeatProfile
      ring
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only [logarithmicHeatProfile, J, L, g, E, A, U, W]
      rw [Real.log_exp]
      field_simp [Real.exp_ne_zero]
      ring

end SBM
