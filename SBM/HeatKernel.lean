import SBM.Statement
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SBM

theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < heatKernel t x := by
  rw [heatKernel, if_pos ht]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

theorem heatKernel_sub_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    heatKernel t (x - y) = gaussianPDFReal x ⟨t, ht.le⟩ y := by
  rw [heatKernel, if_pos ht, gaussianPDFReal]
  congr 3
  ring

theorem integrable_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y)) := by
  simpa only [heatKernel_sub_eq_gaussianPDFReal ht] using
    integrable_gaussianPDFReal x ⟨t, ht.le⟩

theorem integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, heatKernel t (x - y)) = 1 := by
  have hvar : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 := by
    intro heq
    exact ht.ne' (congrArg (fun v : ℝ≥0 => (v : ℝ)) heq)
  simpa only [heatKernel_sub_eq_gaussianPDFReal ht] using
    integral_gaussianPDFReal_eq_one x hvar

theorem tent_le_one (x : ℝ) : tent x ≤ 1 := by
  unfold tent
  exact max_le (sub_le_self _ (abs_nonneg x)) zero_le_one

/-- The mass-one heat kernel preserves the interval containing the tent values. -/
theorem heatFlow_tent_bounds {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ heatFlow tent t x ∧ heatFlow tent t x ≤ 1 := by
  rw [heatFlow, if_pos ht]
  have hker := integrable_heatKernel_sub ht x
  have hprod : Integrable (fun y => heatKernel t (x - y) * tent y) := by
    refine hker.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((measurable_gaussianPDFReal x ⟨t, ht.le⟩).aestronglyMeasurable.mul
        continuous_tent.measurable.aestronglyMeasurable).congr
        (ae_of_all _ fun y => by
          change gaussianPDFReal x ⟨t, ht.le⟩ y * tent y = heatKernel t (x - y) * tent y
          rw [heatKernel_sub_eq_gaussianPDFReal ht])
    · rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos ht _).le (tent_nonneg _))]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (tent_le_one y) (heatKernel_pos ht (x - y)).le
  refine ⟨integral_nonneg (fun y => mul_nonneg (heatKernel_pos ht _).le (tent_nonneg _)), ?_⟩
  rw [← integral_heatKernel_sub ht x]
  apply integral_mono hprod hker
  intro y
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (tent_le_one y) (heatKernel_pos ht (x - y)).le

end SBM
