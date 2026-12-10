import SBM.RegularizedConvolution
import SBM.SelectionScreenedVariance

open MeasureTheory Set

namespace SBM.SelectionVarianceIsometry

open SBM

/-- Write the existing product-space Walsh isometry for the regularized
convolution in the iterated form used by the screened variance bound. -/
theorem regularizedConvolution_isometry_iterated {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    (η : ℝ) (u : Field Ω) (r y : ℝ) (g : PredictableL2 F)
    (hg : g.val =ᵐ[noiseProductMeasure P] regularizedConvolutionIntegrand η u r y) :
    (∫ ω, W.walshIntegral.integral g ω ^ 2 ∂P) =
      ∫ l in Ioo 0 r, ∫ z, heatKernel (r - l) (y - z) ^ 2 *
        (∫ ω, regularizedCoeff η (u ω l z) ^ 2 ∂P) := by
  let f := fun p : Ω × SpaceTime => regularizedConvolutionIntegrand η u r y p ^ 2
  have he : (fun p => g.val p ^ 2) =ᵐ[P.prod intensity] f :=
    hg.fun_comp (fun q : ℝ => q ^ 2)
  have hi : Integrable f (P.prod intensity) := g.squareIntegrable.integrable_sq.congr he
  have hprod : intensity = (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [W.integral_sq_walshIntegral g]
  change (∫ p, g.val p ^ 2 ∂P.prod intensity) = _
  rw [integral_congr_ae he, integral_prod_symm _ hi]
  have hs := hi.integral_prod_right
  rw [hprod] at hs ⊢
  rw [integral_prod _ hs]
  let rate := fun l => ∫ z, heatKernel (r - l) (y - z) ^ 2 *
    (∫ ω, regularizedCoeff η (u ω l z) ^ 2 ∂P)
  have hrate : (fun l => ∫ z, ∫ ω, f (ω, l, z) ∂P) = (Ioo 0 r).indicator rate := by
    ext l
    by_cases hl : l ∈ Ioo 0 r
    · rw [indicator_of_mem hl]
      simp only [f, regularizedConvolutionIntegrand, convolutionKernel,
        if_pos (show 0 < l ∧ l < r from hl), mul_pow, integral_const_mul, rate]
    · rw [indicator_of_notMem hl]
      simp only [f, regularizedConvolutionIntegrand, convolutionKernel,
        if_neg (show ¬(0 < l ∧ l < r) from hl), zero_mul, zero_pow (by decide : 2 ≠ 0), integral_zero]
  change (∫ l in Ioi (0 : ℝ), ∫ z, ∫ ω, f (ω, l, z) ∂P) = _
  rw [hrate, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo 0 r ⊆ Ioi (0 : ℝ) from fun _ hl => hl.1)]

end SBM.SelectionVarianceIsometry
