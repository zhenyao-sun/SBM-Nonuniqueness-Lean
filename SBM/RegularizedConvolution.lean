import SBM.WalshMartingale

open MeasureTheory

namespace SBM

/-- The deterministic weighting in a positive-time stochastic convolution. -/
noncomputable def convolutionKernel (t x : ℝ) (p : SpaceTime) : ℝ :=
  if 0 < p.1 ∧ p.1 < t then heatKernel (t - p.1) (x - p.2) else 0

/-- The regularized noise integrand in the mild equation. -/
noncomputable def regularizedConvolutionIntegrand {Ω : Type} (η : ℝ)
    (u : Field Ω) (t x : ℝ) (z : Ω × SpaceTime) : ℝ :=
  convolutionKernel t x z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)

/-- Subtracting Walsh integrals preserves squared distance in the two
underlying L² spaces. -/
theorem WhiteNoise.integral_sq_sub_walshIntegral {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (g h : PredictableL2 F) :
    (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) =
      ∫ z, (g.val z - h.val z) ^ 2 ∂noiseProductMeasure P := by
  let d : PredictableL2 F :=
    { val := fun z => g.val z - h.val z
      predictable := g.predictable.sub h.predictable
      squareIntegrable := g.squareIntegrable.sub h.squareIntegrable }
  have hlin : W.walshIntegral.integral d =
      W.walshIntegral.integral g - W.walshIntegral.integral h := by
    have heq := W.walshIntegral.linear 1 (-1) g h d
      (ae_of_all _ (fun z => by simp [d, sub_eq_add_neg]))
    simpa [sub_eq_add_neg] using heq
  calc
    _ = ∫ ω, W.walshIntegral.integral d ω ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (W.walshIntegral.integral g) (W.walshIntegral.integral h)]
        with ω hω
      rw [hlin, hω]
      rfl
    _ = _ := W.integral_sq_walshIntegral d

/-- The difference of two regularized stochastic convolutions is controlled
by the heat-kernel-weighted mean square difference of the fields. -/
theorem WhiteNoise.integral_sq_sub_regularizedConvolution {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    (u v : Field Ω) (t x : ℝ) (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (hh : h.val = regularizedConvolutionIntegrand η v t x)
    (hi : Integrable (fun z : Ω × SpaceTime => (convolutionKernel t x z.2) ^ 2 *
      (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2) (noiseProductMeasure P)) :
    (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) ≤
      (2 * Real.sqrt η)⁻¹ ^ 2 *
        ∫ z, (convolutionKernel t x z.2) ^ 2 *
          (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2 ∂noiseProductMeasure P := by
  have hzero : 0 ≤ (2 * Real.sqrt η : ℝ)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.sqrt_nonneg η))
  calc
    _ = ∫ z, (g.val z - h.val z) ^ 2 ∂noiseProductMeasure P :=
      W.integral_sq_sub_walshIntegral g h
    _ ≤ ∫ z, (2 * Real.sqrt η)⁻¹ ^ 2 *
        ((convolutionKernel t x z.2) ^ 2 *
          (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2) ∂noiseProductMeasure P := by
      apply integral_mono (g.squareIntegrable.sub h.squareIntegrable).integrable_sq (hi.const_mul _)
      intro z
      have hCoeff := abs_regularizedCoeff_sub_le hη (u z.1 z.2.1 z.2.2) (v z.1 z.2.1 z.2.2)
      have hsquare :
          (regularizedCoeff η (u z.1 z.2.1 z.2.2) - regularizedCoeff η (v z.1 z.2.1 z.2.2)) ^ 2 ≤
            ((2 * Real.sqrt η)⁻¹ * (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2)) ^ 2 := by
        apply sq_le_sq.mpr
        rw [abs_mul, abs_of_nonneg hzero, mul_comm]
        simpa only [div_eq_mul_inv] using hCoeff
      change (g.val z - h.val z) ^ 2 ≤ _
      rw [hg, hh]
      simp only [regularizedConvolutionIntegrand, ← mul_sub, mul_pow]
      exact (mul_le_mul_of_nonneg_left hsquare (sq_nonneg _)).trans_eq (by ring)
    _ = _ := integral_const_mul _ _

end SBM
