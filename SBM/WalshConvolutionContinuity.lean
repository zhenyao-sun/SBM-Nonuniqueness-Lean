import SBM.ConvolutionIncrements

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace SBM

theorem integral_sq_sub_convolutionKernel_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : ℝ) :
    (∫ p, (convolutionKernel t x p - convolutionKernel s y p) ^ 2 ∂intensity) ≤
      2 * ((2 * Real.sqrt (|t - s| / 2)) / Real.sqrt Real.pi +
        ∫ p, (convolutionKernel s x p - convolutionKernel s y p) ^ 2 ∂intensity) := by
  have htx := integrable_sq_sub_convolutionKernel hs ht x x
  have hsxy := integrable_sq_sub_convolutionKernel hs hs x y
  have htime : (∫ p, (convolutionKernel t x p - convolutionKernel s x p) ^ 2 ∂intensity) ≤
      (2 * Real.sqrt (|t - s| / 2)) / Real.sqrt Real.pi := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact integral_sq_sub_convolutionKernel_time_le hs hst x
    · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      simpa only [sub_sq_comm] using integral_sq_sub_convolutionKernel_time_le ht hts x
  calc
    _ ≤ ∫ p, (2 * (convolutionKernel t x p - convolutionKernel s x p) ^ 2 +
          2 * (convolutionKernel s x p - convolutionKernel s y p) ^ 2) ∂intensity := by
      apply integral_mono (integrable_sq_sub_convolutionKernel hs ht x y)
        ((htx.const_mul 2).add (hsxy.const_mul 2))
      intro p
      change (convolutionKernel t x p - convolutionKernel s y p) ^ 2 ≤
        2 * (convolutionKernel t x p - convolutionKernel s x p) ^ 2 +
          2 * (convolutionKernel s x p - convolutionKernel s y p) ^ 2
      nlinarith [sq_nonneg (convolutionKernel t x p - 2 * convolutionKernel s x p +
        convolutionKernel s y p)]
    _ = 2 * ((∫ p, (convolutionKernel t x p - convolutionKernel s x p) ^ 2 ∂intensity) +
        ∫ p, (convolutionKernel s x p - convolutionKernel s y p) ^ 2 ∂intensity) := by
      rw [integral_add (htx.const_mul 2) (hsxy.const_mul 2), integral_const_mul, integral_const_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right htime _) (by norm_num)

theorem dist_sq_L2_eq_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : Lp ℝ 2 P) : dist A B ^ 2 = ∫ ω, (A ω - B ω) ^ 2 ∂P := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub A B] with ω hω
  change ((A - B : Lp ℝ 2 P) ω) * ((A - B : Lp ℝ 2 P) ω) = _
  rw [hω, pow_two]
  rfl

/-- Convolution with a fixed jointly measurable coefficient field and a
uniform bound on its pointwise second moments is jointly continuous in
time and space as an L²-valued map. -/
theorem WhiteNoise.continuous_walshConvolution {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (c : Ω × SpaceTime → ℝ) (hc : Measurable c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (g : ℝ≥0 × ℝ → PredictableL2 F)
    (hg : ∀ p z, (g p).val z = convolutionKernel p.1 p.2 z.2 * c z) :
    Continuous (fun p => W.walshIntegral.integral (g p)) := by
  let A (p : ℝ≥0 × ℝ) := W.walshIntegral.integral (g p)
  apply continuous_iff_continuousAt.mpr
  intro q
  change Tendsto A (𝓝 q) (𝓝 (A q))
  rw [tendsto_iff_dist_tendsto_zero]
  let b (p : ℝ≥0 × ℝ) :=
    2 * M * ((2 * Real.sqrt (|(p.1 : ℝ) - q.1| / 2)) / Real.sqrt Real.pi +
      ∫ z, (convolutionKernel q.1 p.2 z - convolutionKernel q.1 q.2 z) ^ 2 ∂intensity)
  have hbcont : Continuous b := by
    unfold b
    apply continuous_const.mul
    apply Continuous.add
    · exact (continuous_const.mul
        (((NNReal.continuous_coe.comp continuous_fst).sub continuous_const).abs.div_const _).sqrt).div_const _
    · exact (continuous_integral_sq_sub_convolutionKernel_space q.1.coe_nonneg q.2).comp continuous_snd
  have hbq : b q = 0 := by simp [b]
  have hbound (p : ℝ≥0 × ℝ) : dist (A p) (A q) ^ 2 ≤ b p := by
    rw [dist_sq_L2_eq_integral]
    exact (W.integral_sq_sub_walshConvolution_le c hc hi hb q.1.coe_nonneg
      p.1.coe_nonneg p.2 q.2 (g p) (g q) (hg p) (hg q)).trans
        ((mul_le_mul_of_nonneg_left
          (integral_sq_sub_convolutionKernel_le q.1.coe_nonneg p.1.coe_nonneg p.2 q.2) hM).trans_eq
            (by unfold b; ring))
  have hroot : Tendsto (fun p => Real.sqrt (b p)) (𝓝 q) (𝓝 0) := by
    simpa [hbq] using (hbcont.sqrt.continuousAt (x := q)).tendsto
  refine tendsto_const_nhds.squeeze hroot (fun _ => dist_nonneg) (fun p => ?_)
  exact Real.le_sqrt_of_sq_le (hbound p)

end SBM
