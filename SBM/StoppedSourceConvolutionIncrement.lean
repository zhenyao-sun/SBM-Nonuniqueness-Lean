import SBM.ConvolutionEnergy
import SBM.PredictableDuhamel
import SBM.ControlledSourceBudgetIncrements

open MeasureTheory Set

namespace SBM

/-- A time-supported deterministic source has the same convolution in
the causal equation and on its stopped source-budget slab. -/
theorem driftConvolution_eq_budgetedSourceConvolution_of_support
    {Ω : Type} (D : Field Ω) (ω : Ω) {a b t : ℝ} (ha : 0 ≤ a) (hbt : b < t)
    (hSupport : ∀ r ∉ Ioc a b, ∀ y, D ω r y = 0) (x : ℝ) :
    driftConvolution D ω t x =
      budgetedSourceConvolution (fun p => D ω p.1 p.2) a b t x := by
  let S := Ioc a b ×ˢ (univ : Set ℝ)
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hRestrict : intensity.restrict S =
      (volume.restrict (Ioc a b)).prod (volume : Measure ℝ) := by
    rw [intensity_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc a b ⊆ Ioi 0 from fun _ h => ha.trans_lt h.1)]
  rw [driftConvolution, budgetedSourceConvolution, ← hRestrict, ← integral_indicator hS]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    by_cases hp : p.1 ∈ Ioc a b
    · have hp' : 0 < p.1 ∧ p.1 < t := ⟨ha.trans_lt hp.1, hp.2.trans_lt hbt⟩
      simp only [convolutionKernel, if_pos hp', indicator_of_mem (show p ∈ S from ⟨hp, mem_univ _⟩)]
    · rw [indicator_of_notMem (show p ∉ S from fun h => hp h.1)]
      dsimp only
      rw [hSupport p.1 hp p.2, mul_zero]

/-- The stopped control convolution inherits the signed variation
budget without introducing a regularization-dependent moment bound. -/
theorem stoppedSource_driftConvolution_increment
    {Ω : Type} (D : Field Ω) (ω : Ω) {a b δ s t m : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hδ : 0 < δ) (hgap : b + δ ≤ s) (hst : s ≤ t)
    (hSupport : ∀ r ∉ Ioc a b, ∀ y, D ω r y = 0) (x y : ℝ)
    (hD : Integrable (fun p : SpaceTime => D ω p.1 p.2)
      ((volume.restrict (Ioc a b)).prod volume))
    (hm : (∫ r in a..b, ∫ z, |D ω r z|) ≤ m) :
    |driftConvolution D ω t x - driftConvolution D ω s y| ≤
      m * delayedKernelLipschitzConstant δ *
        (|x - y| + (∫ z, |z| ∂pointSourceStandardGaussian) * Real.sqrt (t - s)) := by
  have hbs : b < s := by linarith
  rw [driftConvolution_eq_budgetedSourceConvolution_of_support D ω ha (hbs.trans_le hst) hSupport,
    driftConvolution_eq_budgetedSourceConvolution_of_support D ω ha hbs hSupport]
  rw [intervalIntegral.integral_of_le hab] at hm
  exact budgetedSourceConvolution_after_lag_increment hδ hgap hst x y hD hm

end SBM
