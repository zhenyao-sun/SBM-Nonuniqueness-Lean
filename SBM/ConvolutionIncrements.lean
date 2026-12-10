import SBM.ConvolutionEnergy

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

private theorem integral_convolutionKernel_cross_slice {s t x y r : ℝ} (hst : s ≤ t) :
    (∫ z, convolutionKernel t x (r, z) * convolutionKernel s y (r, z)) =
      (Ioo 0 s).indicator (fun r => heatKernel (t - r + (s - r)) (x - y)) r := by
  by_cases hr : r ∈ Ioo 0 s
  · have hs : 0 < r ∧ r < s := hr
    have ht : 0 < r ∧ r < t := ⟨hr.1, hr.2.trans_le hst⟩
    have hsym (z : ℝ) : heatKernel (s - r) (y - z) = heatKernel (s - r) (z - y) := by
      rw [show z - y = -(y - z) by ring, heatKernel_neg]
    simp only [convolutionKernel, if_pos hs, if_pos ht, hsym, indicator_of_mem hr]
    exact integral_heatKernel_mul_heatKernel (sub_pos.mpr ht.2) (sub_pos.mpr hs.2) x y
  · simp [convolutionKernel, show ¬(0 < r ∧ r < s) from hr]

private theorem heatKernel_cross_slice_at_zero {s t r : ℝ} (hst : s ≤ t) :
    (Ioo 0 s).indicator (fun r => heatKernel (t - r + (s - r)) 0) r =
      (Ioo 0 s).indicator (fun r => (Real.sqrt Real.pi)⁻¹ / 2 *
        (Real.sqrt ((s + t) / 2 - r))⁻¹) r := by
  by_cases hr : r ∈ Ioo 0 s
  · simp only [indicator_of_mem hr]
    have hc : 0 < (s + t) / 2 - r := by linarith [hr.2]
    have heq : t - r + (s - r) = 2 * ((s + t) / 2 - r) := by ring
    rw [heq]
    simp only [heatKernel, if_pos (show 0 < 2 * ((s + t) / 2 - r) by positivity),
      zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [show 2 * Real.pi * (2 * ((s + t) / 2 - r)) = (4 * Real.pi) * ((s + t) / 2 - r) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
      show Real.sqrt 4 = 2 by
        convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1; norm_num,
      mul_inv_rev, mul_inv_rev]
    ring
  · simp [hr]

private theorem integrable_convolutionKernel_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : ℝ) : Integrable (fun p => convolutionKernel t x p * convolutionKernel s y p) intensity := by
  have hsum := ((integrable_sq_convolutionKernel ht x).add
    (integrable_sq_convolutionKernel hs y)).const_mul (1 / 2)
  refine hsum.mono' (((measurable_convolutionKernel t x).mul
    (measurable_convolutionKernel s y)).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact le_of_sub_nonneg (by
    dsimp
    nlinarith [sq_nonneg (|convolutionKernel t x p| - |convolutionKernel s y p|),
      sq_abs (convolutionKernel t x p), sq_abs (convolutionKernel s y p)])

/-- The exact space-time inner product of the two time-truncated kernels at
a common spatial point. -/
theorem integral_convolutionKernel_cross_time {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    (∫ p, convolutionKernel t x p * convolutionKernel s x p ∂intensity) =
      (Real.sqrt ((s + t) / 2) - Real.sqrt ((s + t) / 2 - s)) / Real.sqrt Real.pi := by
  have hi := integrable_convolutionKernel_mul hs (hs.trans hst) x x
  rw [intensity_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_convolutionKernel_cross_slice hst, sub_self, heatKernel_cross_slice_at_zero hst]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo 0 s ⊆ Ioi 0 from fun _ h => h.1), integral_const_mul,
    (invSqrt_lag_interval hs (show s ≤ (s + t) / 2 by linarith)).2, sub_zero]
  ring

private theorem sq_sub_convolutionKernel_eq (s t x y : ℝ) (p : SpaceTime) :
    (convolutionKernel t x p - convolutionKernel s y p) ^ 2 =
      (convolutionKernel t x p ^ 2 + convolutionKernel s y p ^ 2) -
        2 * (convolutionKernel t x p * convolutionKernel s y p) := by ring

theorem integrable_sq_sub_convolutionKernel {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : ℝ) :
    Integrable (fun p => (convolutionKernel t x p - convolutionKernel s y p) ^ 2) intensity := by
  simp_rw [sq_sub_convolutionKernel_eq]
  exact ((integrable_sq_convolutionKernel ht x).add (integrable_sq_convolutionKernel hs y)).sub
    ((integrable_convolutionKernel_mul hs ht x y).const_mul 2)

/-- The temporal (L^2) increment of the kernel is bounded by the square
root of the time difference. -/
theorem integral_sq_sub_convolutionKernel_time_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    (∫ p, (convolutionKernel t x p - convolutionKernel s x p) ^ 2 ∂intensity) ≤
      (2 * Real.sqrt ((t - s) / 2)) / Real.sqrt Real.pi := by
  have ht := hs.trans hst
  have hts := integrable_convolutionKernel_mul hs ht x x
  have h₁ := integrable_sq_convolutionKernel ht x
  have h₂ := integrable_sq_convolutionKernel hs x
  simp_rw [sq_sub_convolutionKernel_eq]
  have hsplit := integral_sub (h₁.add h₂) (hts.const_mul 2)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, show (∫ p, convolutionKernel t x p ^ 2 + convolutionKernel s x p ^ 2 ∂intensity) =
    (∫ p, convolutionKernel t x p ^ 2 ∂intensity) +
      (∫ p, convolutionKernel s x p ^ 2 ∂intensity) from integral_add h₁ h₂, integral_const_mul,
    integral_sq_convolutionKernel ht, integral_sq_convolutionKernel hs,
    integral_convolutionKernel_cross_time hs hst]
  have hsq : Real.sqrt t + Real.sqrt s ≤ 2 * Real.sqrt ((s + t) / 2) := by
    have h₃ := Real.sq_sqrt (show 0 ≤ (s + t) / 2 by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [Real.sq_sqrt ht, Real.sq_sqrt hs,
      sq_nonneg (Real.sqrt t - Real.sqrt s)]
  have heq : (s + t) / 2 - s = (t - s) / 2 := by ring
  rw [heq]
  have hbound := div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg Real.pi)
  linarith [show (Real.sqrt t + Real.sqrt s) / Real.sqrt Real.pi =
    Real.sqrt t / Real.sqrt Real.pi + Real.sqrt s / Real.sqrt Real.pi by ring,
    show (2 * Real.sqrt ((s + t) / 2)) / Real.sqrt Real.pi =
      2 * (Real.sqrt ((s + t) / 2) / Real.sqrt Real.pi) by ring,
    show (Real.sqrt ((s + t) / 2) - Real.sqrt ((t - s) / 2)) / Real.sqrt Real.pi =
      Real.sqrt ((s + t) / 2) / Real.sqrt Real.pi -
        Real.sqrt ((t - s) / 2) / Real.sqrt Real.pi by ring,
    show (2 * Real.sqrt ((t - s) / 2)) / Real.sqrt Real.pi =
      2 * (Real.sqrt ((t - s) / 2) / Real.sqrt Real.pi) by ring]

private theorem integral_convolutionKernel_cross_space_eq {t : ℝ} (ht : 0 ≤ t)
    (x y : ℝ) :
    (∫ p, convolutionKernel t x p * convolutionKernel t y p ∂intensity) =
      ∫ r in Ioo 0 t, heatKernel (t - r + (t - r)) (x - y) := by
  have hi := integrable_convolutionKernel_mul ht ht x y
  rw [intensity_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_convolutionKernel_cross_slice le_rfl]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo 0 t ⊆ Ioi 0 from fun _ h => h.1)]

/-- Spatial shifts at fixed time are continuous in the squared space-time
kernel distance. -/
theorem continuous_integral_sq_sub_convolutionKernel_space {t : ℝ} (ht : 0 ≤ t)
    (y : ℝ) :
    Continuous (fun x => ∫ p, (convolutionKernel t x p - convolutionKernel t y p) ^ 2 ∂intensity) := by
  have heq (x : ℝ) :
      (∫ p, (convolutionKernel t x p - convolutionKernel t y p) ^ 2 ∂intensity) =
        2 * (Real.sqrt t / Real.sqrt Real.pi) -
          2 * ∫ r in Ioo 0 t, heatKernel (t - r + (t - r)) (x - y) := by
    have h₁ := integrable_sq_convolutionKernel ht x
    have h₂ := integrable_sq_convolutionKernel ht y
    have hsplit := integral_sub (h₁.add h₂) ((integrable_convolutionKernel_mul ht ht x y).const_mul 2)
    simp only [Pi.add_apply] at hsplit
    simp_rw [sq_sub_convolutionKernel_eq]
    rw [hsplit, integral_add h₁ h₂, integral_const_mul, integral_sq_convolutionKernel ht,
      integral_sq_convolutionKernel ht, integral_convolutionKernel_cross_space_eq ht]
    ring
  simp_rw [heq]
  apply continuous_const.sub (continuous_const.mul ?_)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hbound :
      IntegrableOn (fun r => heatKernel (t - r + (t - r)) 0) (Ioo 0 t) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mp
    change Integrable (fun r : ℝ =>
      (Ioo 0 t).indicator (fun r => heatKernel (t - r + (t - r)) 0) r)
    simp_rw [heatKernel_cross_slice_at_zero (s := t) (t := t) le_rfl]
    rw [show (t + t) / 2 = t by ring]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((invSqrt_lag_interval ht le_rfl).1.const_mul _)
  refine continuousAt_of_dominated ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun x' => Measurable.aestronglyMeasurable ?_
    unfold heatKernel
    have hl : Measurable fun r : ℝ => t - r + (t - r) := by fun_prop
    refine Measurable.ite (measurableSet_lt measurable_const hl) ?_ measurable_const
    exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul hl)).inv.mul
      (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul hl)))
  · exact Eventually.of_forall fun x' =>
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        have hlag : 0 < t - r + (t - r) := by linarith [hr.2]
        exact heatKernel_le_at_zero hlag _
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
    have hlag : 0 < t - r + (t - r) := by linarith [hr.2]
    exact ((continuous_heatKernel hlag).comp (continuous_id.sub continuous_const)).continuousAt

/-- For a fixed coefficient field, the squared difference of the Walsh
convolutions is controlled by the deterministic squared kernel distance. -/
theorem WhiteNoise.integral_sq_sub_walshConvolution_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (c : Ω × SpaceTime → ℝ) (hc : Measurable c)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℝ) (g h : PredictableL2 F)
    (hg : ∀ z, g.val z = convolutionKernel t x z.2 * c z)
    (hh : ∀ z, h.val z = convolutionKernel s y z.2 * c z) :
    (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) ≤
      M * ∫ p, (convolutionKernel t x p - convolutionKernel s y p) ^ 2 ∂intensity := by
  obtain ⟨_, hbound⟩ := integral_noise_weight_mul_le
    (fun p => (convolutionKernel t x p - convolutionKernel s y p) ^ 2)
    (((measurable_convolutionKernel t x).sub (measurable_convolutionKernel s y)).pow_const 2)
    (fun _ => sq_nonneg _) (integrable_sq_sub_convolutionKernel hs ht x y)
    (fun z => c z ^ 2) (hc.pow_const 2) (fun _ => sq_nonneg _) hi hb
  rw [W.integral_sq_sub_walshIntegral]
  simp_rw [hg, hh, ← sub_mul, mul_pow]
  exact hbound

end SBM
