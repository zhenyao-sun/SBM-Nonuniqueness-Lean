import SBM.RegularizedHeatConditionalMean

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- On any screen measurable at the earlier time, the squared deviation
from the propagated field has exactly the future Walsh energy. -/
theorem WhiteNoise.setIntegral_sq_regularized_mild_sub_heatFlow (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ t →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u r y ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    (x : ℝ) (A : Set Ω) (hA : MeasurableSet[F.filtration s] A) :
    (∫ ω in A, (u ω t x - heatFlow (u ω s) (t - s) x) ^ 2 ∂P) =
      ∫ z in (futureEvent A s ∩ timeCut Ω t), regularizedConvolutionIntegrand η u t x z ^ 2
        ∂noiseProductMeasure P := by
  obtain ⟨g, hg, hm⟩ := hmild t (hs.trans hst) le_rfl x
  let I : Ω → ℝ := W.walshIntegral.integral g
  have hm' : (fun ω => u ω t x) =ᵐ[P] (fun _ => heatFlow f t x) + I := hm
  have hcut := W.condExp_integral_eq_restrictTime g s
  have hcond := (condExp_congr_ae hm').trans
    (condExp_add (integrable_const (heatFlow f t x)) ((Lp.memLp (W.walshIntegral.integral g)).integrable
      (by norm_num)) (F.filtration s))
  have hmean := W.condExp_regularized_mild_heatFlow hη hf hB u hu hs hst hM hU hmild x
  have hfull := W.walshProcess_full_when_supported g t (fun z hz => by
    rw [hg, regularizedConvolutionIntegrand, convolutionKernel, if_neg, zero_mul]
    exact fun hp => hz ⟨mem_univ _, ⟨hp.1, hp.2.le⟩, mem_univ _⟩)
  have hdiff : ∀ᵐ ω ∂P, u ω t x - heatFlow (u ω s) (t - s) x =
      W.walshProcess g t ω - W.walshProcess g s ω := by
    filter_upwards [hm', hcond, hcut, hmean, hfull, W.walshProcess_ae_eq g s]
      with ω hω hc hk hm hT hS
    rw [hω, ← hm, hc, Pi.add_apply, Pi.add_apply, condExp_const (F.filtration.le s), hk, hT, hS]
    change heatFlow f t x + I ω - (heatFlow f t x + W.walshIntegral.integral (g.restrictTime s) ω) =
      I ω - W.walshIntegral.integral (g.restrictTime s) ω
    ring
  calc
    _ = ∫ ω in A, (W.walshProcess g t ω - W.walshProcess g s ω) ^ 2 ∂P := by
      apply integral_congr_ae
      exact ae_restrict_of_ae (hdiff.mono fun ω hω => congrArg (fun r : ℝ => r ^ 2) hω)
    _ = _ := by rw [W.setIntegral_sq_walsh_increment g A hs.le hst.le hA, hg]

end SBM
