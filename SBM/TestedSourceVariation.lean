import SBM.TestedSourceHistory

open MeasureTheory Set Filter

namespace SBM

/-- The total spatial variation of a source on a slab bounds the
tested source primitive at every time within that slab. -/
theorem abs_testedSourcePrimitive_le_of_variation {s t T B M : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) (hB : 0 ≤ B)
    (source : ℝ → ℝ → ℝ) (hSource : Measurable (fun z : ℝ × ℝ => source z.1 z.2))
    (hI : Integrable (fun z : ℝ × ℝ => source z.1 z.2) ((volume.restrict (Ioc s T)).prod volume))
    (hM : (∫ r in s..T, ∫ x, |source r x|) ≤ M)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hBound : ∀ x, |φ x| ≤ B) :
    |∫ r in s..t, ∫ x, φ x * source r x| ≤ B * M := by
  let μ := (volume : Measure ℝ).restrict (Ioc s T)
  let ν := (volume : Measure ℝ).restrict (Ioc s t)
  let rate := fun r => ∫ x, φ x * source r x
  let total := fun r => ∫ x, |source r x|
  have hdom : ν ≤ μ := Measure.restrict_mono (Ioc_subset_Ioc_right htT) le_rfl
  have htI : Integrable (fun z : ℝ × ℝ => φ z.2 * source z.1 z.2) (μ.prod volume) := by
    apply (hI.norm.const_mul B).mono' ((hφ.comp measurable_snd).mul hSource).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBound z.2) (abs_nonneg _)
  have hRate : Integrable rate μ := htI.integral_prod_left
  have hTotal : Integrable total μ := by simpa only [Real.norm_eq_abs] using hI.norm.integral_prod_left
  rw [intervalIntegral.integral_of_le hst]
  change |∫ r, rate r ∂ν| ≤ _
  calc
    _ ≤ ∫ r, |rate r| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ r, B * total r ∂ν := by
      apply integral_mono_ae (hRate.mono_measure hdom).abs ((hTotal.mono_measure hdom).const_mul B)
      apply ae_mono hdom
      filter_upwards [htI.prod_right_ae, hI.prod_right_ae] with r hrt hr
      rw [← integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono hrt.abs (hr.abs.const_mul B)
        (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hBound x) (abs_nonneg _)))
    _ ≤ ∫ r, B * total r ∂μ := integral_mono_measure hdom
      (ae_of_all _ fun _ => mul_nonneg hB (integral_nonneg (fun _ => abs_nonneg _))) (hTotal.const_mul B)
    _ ≤ B * M := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [intervalIntegral.integral_of_le (hst.trans htT), total, μ] using hM

end SBM
