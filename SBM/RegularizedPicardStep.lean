import SBM.PredictableConvolution

open MeasureTheory Set ProbabilityTheory

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem restrictTime_ofRegularized {η : ℝ} {u : Field Ω} {t x : ℝ}
    (g : PredictableL2 F) (hg : g.val = regularizedConvolutionIntegrand η u t x)
    {s : ℝ} (hts : t ≤ s) : g.restrictTime s = g := by
  have hv : (g.restrictTime s).val = g.val := by
    funext z
    change (timeCut Ω s).indicator g.val z = g.val z
    by_cases hz : z ∈ timeCut Ω s
    · exact indicator_of_mem hz _
    · have hlag : ¬(0 < z.2.1 ∧ z.2.1 < t) := by
        intro hh
        exact hz (by simp [timeCut, hh.1, hh.2.le.trans hts])
      simp [hg, hz, regularizedConvolutionIntegrand, convolutionKernel, hlag]
  cases g
  exact PredictableL2.mk.injEq .. |>.mpr hv

/-- At the evaluation time the adapted representative agrees almost surely
with the untruncated Walsh integral. -/
theorem WhiteNoise.walshProcess_ae_eq_ofRegularized (W : WhiteNoise F)
    {η : ℝ} {u : Field Ω} {t x : ℝ}
    (g : PredictableL2 F) (hg : g.val = regularizedConvolutionIntegrand η u t x) :
    W.walshProcess g t =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ) := by
  have h := W.walshProcess_ae_eq g t
  rw [restrictTime_ofRegularized g hg le_rfl] at h
  exact h

/-- The time-truncated Walsh integral has mean zero. -/
theorem WhiteNoise.integral_walshProcess_eq_zero (W : WhiteNoise F)
    (g : PredictableL2 F) (t : ℝ) :
    ∫ ω, W.walshProcess g t ω ∂P = 0 := by
  let d := g.restrictTime 0
  have hd : d.val = 0 := by
    funext z
    simp [d, PredictableL2.restrictTime, PredictableL2.restrict, timeCut]
  have hdint : W.walshIntegral.integral d = 0 := by
    apply norm_eq_zero.mp
    rw [W.walshIntegral.isometry, Lp.norm_toLp, hd, eLpNorm_zero, ENNReal.toReal_zero]
  calc
    _ = ∫ ω, W.walshIntegral.integral g ω ∂P := integral_condExp (F.filtration.le t)
    _ = ∫ ω, W.walshProcess g 0 ω ∂P := (integral_condExp (F.filtration.le 0)).symm
    _ = ∫ ω, W.walshIntegral.integral d ω ∂P := integral_congr_ae (W.walshProcess_ae_eq g 0)
    _ = 0 := by rw [hdint]; simp

/-- The mean-square Picard bound also holds for the filtration-measurable
representatives at each evaluation point. -/
theorem WhiteNoise.integral_sq_sub_walshProcess_ofRegularized_le (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) (u v : Field Ω) {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (hh : h.val = regularizedConvolutionIntegrand η v t x)
    (hm : Measurable (fun z : Ω × SpaceTime =>
      u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2))
    {M : ℝ}
    (hi : ∀ p : SpaceTime, Integrable (fun ω => (u ω p.1 p.2 - v ω p.1 p.2) ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, (u ω p.1 p.2 - v ω p.1 p.2) ^ 2 ∂P) ≤ M) :
    (∫ ω, (W.walshProcess g t ω - W.walshProcess h t ω) ^ 2 ∂P) ≤
      ((2 * Real.sqrt η)⁻¹ ^ 2 * (Real.sqrt t / Real.sqrt Real.pi)) * M := by
  calc
    _ = ∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [W.walshProcess_ae_eq_ofRegularized g hg,
        W.walshProcess_ae_eq_ofRegularized h hh] with ω hωg hωh
      simp only [hωg, hωh]
    _ ≤ _ := W.integral_sq_sub_regularizedConvolution_le hη u v ht x g h hg hh hm hi hb

end SBM
