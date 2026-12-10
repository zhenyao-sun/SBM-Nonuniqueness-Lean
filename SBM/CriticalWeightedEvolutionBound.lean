import SBM.HeatTimeIntegratingFactor

open MeasureTheory Set Filter

namespace SBM

open private primitive_integratingFactor from SBM.HeatTimeIntegratingFactor

/-- The backward critical test loses a factor of exactly
(1+\lambda T/2) and an additive integrated error. The hypothesis is
the actual lower drift inequality, expressed for its time primitive. -/
theorem critical_weighted_evolution_lower {T q ε H₀ M : ℝ}
    (hT : 0 ≤ T) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : Measurable g) (hgB : ∀ r ∈ Ioo 0 T, |g r| ≤ M)
    (hRate : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      -(q / 2 / (1 + q * (T - r) / 2)) * (H₀ + ∫ s in Ioo 0 r, g s) - ε ≤ g r) :
    H₀ / (1 + q * T / 2) - ε * T ≤ H₀ + ∫ r in Ioo 0 T, g r := by
  let d (r : ℝ) := 1 + q * (T - r) / 2
  let E (r : ℝ) := (d r)⁻¹
  let L (r : ℝ) := (q / 2) * (E r) ^ 2
  let H (r : ℝ) := H₀ + ∫ s in Ioo 0 r, g s
  have hDm : Continuous d := by unfold d; fun_prop
  have hEm : Measurable E := hDm.measurable.inv
  have hLm : Measurable L := (hEm.pow_const _).const_mul _
  have hD (r : ℝ) (hr : r ∈ Icc 0 T) : 1 ≤ d r := by
    unfold d
    linarith only [div_nonneg (mul_nonneg hq (sub_nonneg.mpr hr.2)) (by norm_num : (0 : ℝ) ≤ 2)]
  have hE (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ E r ∧ E r ≤ 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans (hD r hr)), inv_le_one_of_one_le₀ (hD r hr)⟩
  have hEc : ContinuousOn E (Icc 0 T) :=
    hDm.continuousOn.inv₀ (fun r hr => (zero_lt_one.trans_le (hD r hr)).ne')
  have hLc : ContinuousOn L (Icc 0 T) := continuousOn_const.mul (hEc.pow _)
  have hDeriv (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivAt E (L r) r := by
    have hd := (((hasDerivAt_const r T).sub (hasDerivAt_id r)).const_mul q).div_const 2
    have he := (hd.const_add 1).inv (show d r ≠ 0 from (zero_lt_one.trans_le (hD r hr)).ne')
    convert he using 1
    dsimp [L, E, d]
    rw [inv_pow]
    ring
  have hLB (r : ℝ) (hr : r ∈ Ioo 0 T) : |L r| ≤ q / 2 := by
    have he := hE r (Ioo_subset_Icc_self hr)
    have hL₀ : 0 ≤ L r := mul_nonneg (div_nonneg hq (by norm_num)) (sq_nonneg _)
    exact (abs_of_nonneg hL₀).trans_le
      (mul_le_of_le_one_right (div_nonneg hq (by norm_num)) (pow_le_one₀ he.1 he.2))
  have hEB (r : ℝ) (hr : r ∈ Ioo 0 T) : |E r| ≤ 1 := by
    have he := hE r (Ioo_subset_Icc_self hr)
    exact (abs_of_nonneg he.1).trans_le he.2
  have hFactor := primitive_integratingFactor hg hEm hLm hT hM (div_nonneg hq (by norm_num))
    zero_le_one hgB hLB hEB hLc hDeriv (A := H₀)
  change E T * H T = E 0 * H₀ + ∫ r in Ioo 0 T, (L r * H r + E r * g r) at hFactor
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hGi : Integrable g μ :=
    (integrableOn_const (C := M) (by simp [Real.volume_Ioo])).mono' hg.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => (Real.norm_eq_abs _).trans_le (hgB r hr))
  have hGinterval : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hGi
  have hHc : ContinuousOn H (Icc 0 T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hGinterval (left_mem_uIcc (a := 0) (b := T))
    rw [uIcc_of_le hT] at hc
    refine ((continuousOn_const (c := H₀)).add hc).congr ?_
    intro r hr
    simp [H, intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
  have hLH : Integrable (fun r => L r * H r) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      ((hLc.mul hHc).intervalIntegrable_of_Icc hT)).mono_set Ioo_subset_Ioc_self
  have hEg : Integrable (fun r => E r * g r) μ :=
    hGi.bdd_mul' hEm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => (Real.norm_eq_abs _).trans_le (hEB r hr))
  have hBound : (∫ _ : ℝ, -ε ∂μ) ≤ ∫ r, (L r * H r + E r * g r) ∂μ := by
    apply integral_mono_ae (integrable_const _) (hLH.add hEg)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) T) measurableSet_Ioo,
      hRate] with r hr hr'
    have he := hE r (Ioo_subset_Icc_self hr)
    have h' := mul_le_mul_of_nonneg_left hr' he.1
    have h'' := mul_le_mul_of_nonneg_left he.2 hε
    change E r * (-(q / 2 / d r) * H r - ε) ≤ E r * g r at h'
    rw [div_eq_mul_inv] at h'
    change E r * (-(q / 2 * E r) * H r - ε) ≤ E r * g r at h'
    change -ε ≤ q / 2 * (E r) ^ 2 * H r + E r * g r
    nlinarith only [h', h'']
  have hMass : μ.real univ = T := by
    simp [μ, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hT]
  rw [integral_const, hMass, smul_eq_mul] at hBound
  have hEnd : E T = 1 := by simp [E, d]
  rw [hEnd, one_mul] at hFactor
  have hStart : E 0 * H₀ = H₀ / (1 + q * T / 2) := by
    simp [E, d, div_eq_mul_inv, mul_comm]
  rw [hStart] at hFactor
  unfold H at hFactor
  linarith

end SBM
