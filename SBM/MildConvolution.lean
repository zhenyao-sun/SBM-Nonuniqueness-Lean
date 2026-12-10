import SBM.RegularizedPicardStep

open MeasureTheory

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [MeasurableSpace Ω] in
theorem convolutionIntegrand_eq_kernel_mul (u : Field Ω) (t x : ℝ)
    (z : Ω × SpaceTime) :
    convolutionIntegrand u t x z = convolutionKernel t x z.2 * Real.sqrt (u z.1 z.2.1 z.2.2) := by
  by_cases h : 0 < z.2.1 ∧ z.2.1 < t <;> simp [convolutionIntegrand, convolutionKernel, h]

/-- Construct the unregularized square-root Walsh integrand given a
predictable nonnegative field with a uniform first-moment bound. -/
noncomputable def PredictableL2.ofConvolution (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hn : ∀ ω s y, 0 ≤ u ω s y) {M : ℝ}
    (hi : ∀ p : SpaceTime, Integrable (fun ω => u ω p.1 p.2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, u ω p.1 p.2 ∂P) ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : PredictableL2 F := by
  have hm : Measurable[F.predictable] (convolutionIntegrand u t x) := by
    change Measurable[F.predictable] (fun z => convolutionIntegrand u t x z)
    simp_rw [convolutionIntegrand_eq_kernel_mul]
    exact (F.predictable_convolutionKernel t x).mul (Real.continuous_sqrt.measurable.comp hu)
  refine ⟨convolutionIntegrand u t x, hm,
    (memLp_two_iff_integrable_sq (hm.mono F.predictable_le le_rfl).aestronglyMeasurable).mpr ?_⟩
  obtain ⟨h, _⟩ := integral_convolutionEnergy_le ht x
    (fun z => u z.1 z.2.1 z.2.2) (hu.mono F.predictable_le le_rfl)
    (fun z => hn z.1 z.2.1 z.2.2) hi hb
  simpa only [convolutionIntegrand_eq_kernel_mul, mul_pow, Real.sq_sqrt (hn _ _ _)] using h

/-- On a fixed nonnegative field the coefficient regularization converges
in the Walsh mean square, with an explicit bound at each point. -/
theorem WhiteNoise.integral_sq_sub_regularized_to_sqrt (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η) (u : Field Ω) (hu : ∀ ω s y, 0 ≤ u ω s y)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (hh : h.val = convolutionIntegrand u t x) :
    (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) ≤
      η * (Real.sqrt t / Real.sqrt Real.pi) := by
  have hint : Integrable (fun z => (g.val z - h.val z) ^ 2) (noiseProductMeasure P) :=
    (g.squareIntegrable.sub h.squareIntegrable).integrable_sq
  have hkernel : Integrable (fun p => convolutionKernel t x p ^ 2) intensity :=
    integrable_sq_convolutionKernel ht x
  have hweight : Integrable (fun z : Ω × SpaceTime => convolutionKernel t x z.2 ^ 2)
      (noiseProductMeasure P) := hkernel.comp_snd P
  rw [W.integral_sq_sub_walshIntegral]
  calc
    _ ≤ ∫ z : Ω × SpaceTime, η * convolutionKernel t x z.2 ^ 2 ∂noiseProductMeasure P := by
      apply integral_mono hint (hweight.const_mul _)
      intro z
      have hErr := sqrt_sub_regularizedCoeff_bounds hη (hu z.1 z.2.1 z.2.2)
      have hSq : (regularizedCoeff η (u z.1 z.2.1 z.2.2) -
          Real.sqrt (u z.1 z.2.1 z.2.2)) ^ 2 ≤ η := by
        nlinarith [Real.sq_sqrt hη, mul_nonneg hErr.1
          (sub_nonneg.mpr hErr.2), mul_nonneg (Real.sqrt_nonneg η) (sub_nonneg.mpr hErr.2)]
      change (g.val z - h.val z) ^ 2 ≤ η * convolutionKernel t x z.2 ^ 2
      rw [hg, hh, regularizedConvolutionIntegrand, convolutionIntegrand_eq_kernel_mul,
        ← mul_sub, mul_pow, mul_comm η]
      exact mul_le_mul_of_nonneg_left hSq (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, noiseProductMeasure, integral_prod _ hweight]
      change η * (∫ _ : Ω, (∫ p, convolutionKernel t x p ^ 2 ∂intensity) ∂P) = _
      simp [integral_const, measureReal_def, integral_sq_convolutionKernel ht]

end SBM
