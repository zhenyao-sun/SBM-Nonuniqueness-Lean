import SBM.HeatFlowMass
import Mathlib.Analysis.Convex.Integral

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SBM

/-- Jensen's inequality for the heat kernel, with its exact mass-one
normalization. -/
theorem sq_heatFlow_le_heatFlow_sq {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatFlow f t x ^ 2 ≤ heatFlow (fun y => f y ^ 2) t x := by
  let v : ℝ≥0 := ⟨t, ht.le⟩
  have hv : v ≠ 0 := fun h => ht.ne' (congrArg (fun z : ℝ≥0 => (z : ℝ)) h)
  have hi : Integrable f (gaussianReal x v) :=
    (integrable_const B).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hb y)
  have hi2 : Integrable (fun y => f y ^ 2) (gaussianReal x v) := by
    apply (integrable_const (B ^ 2)).mono' (hf.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
  have hc : ConvexOn ℝ (univ : Set ℝ) (fun y : ℝ => y ^ 2) :=
    (by decide : Even (2 : ℕ)).convexOn_pow
  have h := hc.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hi hi2
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv] at h
  simp only [heatFlow, if_pos ht]
  simpa only [smul_eq_mul, ← heatKernel_sub_eq_gaussianPDFReal ht, v] using h

/-- The heat flow contracts the squared spatial L² norm of a
bounded square-integrable test. -/
theorem integral_sq_heatFlow_le {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (hi : Integrable (fun y => f y ^ 2)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => heatFlow f t x ^ 2) ∧
      (∫ x, heatFlow f t x ^ 2) ≤ ∫ y, f y ^ 2 := by
  have hL := integrable_heatFlow_L1 hi t
  have hmass := integral_heatFlow_eq hi t
  have hm : Measurable (heatFlow f t) :=
    (measurable_heatFlow_pair hf).comp (measurable_const.prodMk measurable_id)
  have hdom := sq_heatFlow_le_heatFlow_sq hf hb ht
  have hI := hL.mono' (hm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom x)
  exact ⟨hI, (integral_mono hI hL hdom).trans_eq hmass⟩

end SBM
