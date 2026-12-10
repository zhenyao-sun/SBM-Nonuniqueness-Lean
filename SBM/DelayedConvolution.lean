import SBM.ConvolutionEnergy

open MeasureTheory

namespace SBM

/-- If two inputs agree through the start of the slab, the regularized
convolution contraction depends only on the length of that slab. -/
theorem WhiteNoise.integral_sq_sub_regularizedConvolution_after_le {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    (u v : Field Ω) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (x : ℝ)
    (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (hh : h.val = regularizedConvolutionIntegrand η v t x)
    (hsame : ∀ ω s y, s ≤ a → u ω s y = v ω s y)
    (hm : Measurable (fun z : Ω × SpaceTime =>
      u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2))
    {M : ℝ}
    (hi : ∀ p : SpaceTime, Integrable (fun ω => (u ω p.1 p.2 - v ω p.1 p.2) ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, (u ω p.1 p.2 - v ω p.1 p.2) ^ 2 ∂P) ≤ M) :
    (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) ≤
      ((2 * Real.sqrt η)⁻¹ ^ 2 * (Real.sqrt (t - a) / Real.sqrt Real.pi)) * M := by
  let D (z : Ω × SpaceTime) := (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2
  have heq : (fun z : Ω × SpaceTime => convolutionKernel t x z.2 ^ 2 * D z) =
      fun z => delayedConvolutionKernel a t x z.2 ^ 2 * D z := by
    funext z
    by_cases hz : a < z.2.1
    · simp [delayedConvolutionKernel, hz]
    · simp [delayedConvolutionKernel, hz, D, hsame _ _ _ (le_of_not_gt hz)]
  obtain ⟨hwi, hwb⟩ := integral_noise_weight_mul_le (fun p => delayedConvolutionKernel a t x p ^ 2)
    ((measurable_delayedConvolutionKernel a t x).pow_const 2) (fun _ => sq_nonneg _)
    (integrable_sq_delayedConvolutionKernel (ha.trans hat) a x)
    D (hm.pow_const 2) (fun _ => sq_nonneg _) hi hb
  rw [← heq] at hwi hwb
  calc
    _ ≤ (2 * Real.sqrt η)⁻¹ ^ 2 *
        ∫ z, convolutionKernel t x z.2 ^ 2 * D z ∂noiseProductMeasure P :=
      W.integral_sq_sub_regularizedConvolution hη u v t x g h hg hh hwi
    _ ≤ (2 * Real.sqrt η)⁻¹ ^ 2 *
        (M * ∫ p, delayedConvolutionKernel a t x p ^ 2 ∂intensity) :=
      mul_le_mul_of_nonneg_left hwb (sq_nonneg _)
    _ = _ := by rw [integral_sq_delayedConvolutionKernel ha hat]; ring

end SBM
