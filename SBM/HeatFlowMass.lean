import SBM.HeatDuhamelSemigroup

open MeasureTheory

namespace SBM

private theorem integrable_heatKernel_shift {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => heatKernel t (x - y)) := by
  simpa only [show ∀ x : ℝ, x - y = -(y - x) by intro x; ring, heatKernel_neg] using
    integrable_heatKernel_sub ht y

private theorem integral_heatKernel_shift {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ x, heatKernel t (x - y)) = 1 := by
  simpa only [show ∀ x : ℝ, x - y = -(y - x) by intro x; ring, heatKernel_neg] using
    integral_heatKernel_sub ht y

private theorem integrable_heatProduct_L1 {f : ℝ → ℝ} (hf : Integrable f)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ => heatKernel t (p.1 - p.2) * f p.2)
      ((volume : Measure ℝ).prod volume) := by
  have hker : Continuous (fun p : ℝ × ℝ => heatKernel t (p.1 - p.2)) :=
    (continuous_heatKernel ht).comp (continuous_fst.sub continuous_snd)
  apply (integrable_prod_iff' (hker.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)).mpr
  refine ⟨ae_of_all _ (fun y => (integrable_heatKernel_shift ht y).mul_const (f y)), ?_⟩
  have hnorm (x y : ℝ) :
      ‖heatKernel t (x - y) * f y‖ = heatKernel t (x - y) * |f y| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
  change Integrable (fun y => ∫ x, ‖heatKernel t (x - y) * f y‖)
  simpa only [hnorm, integral_mul_const, integral_heatKernel_shift ht, one_mul] using hf.abs

/-- Free heat evolution maps integrable data to integrable data. -/
theorem integrable_heatFlow_L1 {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (heatFlow f t) := by
  by_cases ht : 0 < t
  · have heq : heatFlow f t = fun x => ∫ y, heatKernel t (x - y) * f y :=
      funext fun x => by rw [heatFlow, if_pos ht]
    rw [heq]
    exact (integrable_heatProduct_L1 hf ht).integral_prod_left
  · have heq : heatFlow f t = f := funext fun x => by rw [heatFlow, if_neg ht]
    rwa [heq]

/-- The free heat semigroup preserves the integral of any integrable datum. -/
theorem integral_heatFlow_eq {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    (∫ x, heatFlow f t x) = ∫ x, f x := by
  by_cases ht : 0 < t
  · simp only [heatFlow, if_pos ht]
    rw [integral_integral_swap (integrable_heatProduct_L1 hf ht)]
    simp_rw [integral_mul_const, integral_heatKernel_shift ht, one_mul]
  · simp [heatFlow, ht]

/-- Convolution with the free heat kernel contracts the `L¹` norm. -/
theorem integral_abs_heatFlow_le {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    (∫ x, |heatFlow f t x|) ≤ ∫ x, |f x| := by
  have hpoint (x : ℝ) : |heatFlow f t x| ≤ heatFlow (fun y => |f y|) t x := by
    by_cases ht : 0 < t
    · simp only [heatFlow, if_pos ht]
      calc
        _ ≤ ∫ y, |heatKernel t (x - y) * f y| := abs_integral_le_integral_abs
        _ = _ := by simp_rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    · simp [heatFlow, ht]
  calc
    _ ≤ ∫ x, heatFlow (fun y => |f y|) t x :=
      integral_mono (integrable_heatFlow_L1 hf t).abs (integrable_heatFlow_L1 hf.abs t) hpoint
    _ = _ := integral_heatFlow_eq hf.abs t

end SBM
