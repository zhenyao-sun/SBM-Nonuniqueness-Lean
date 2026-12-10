import SBM.ShiftedWalshIntegral
import SBM.WalshCrossRate
import SBM.WalshApproximation

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The full likelihood identity holds for the time-truncated Walsh
process, with the correction expressed as the accumulated cross rate. -/
theorem WhiteNoise.walshProcess_likelihood_ae_eq (W : WhiteNoise F)
    {L : Ω → ℝ} (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    [IsProbabilityMeasure (likelihoodMeasure P L)]
    {M : ℝ} (hM : 0 ≤ M) (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    (k : PredictableL2 F) {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2)
    (W' : WhiteNoise (F.ofLikelihood hLm hLpos))
    (hW : ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator)
    (g : PredictableL2 F) (g' : PredictableL2 (F.ofLikelihood hLm hLpos))
    (hg : g'.val = g.val) {t : ℝ} (ht : 0 ≤ t) :
    W'.walshProcess g' t =ᵐ[likelihoodMeasure P L] fun ω =>
      W.walshProcess g t ω - ∫ r in (0 : ℝ)..t, k.crossRate g ω r := by
  have hQP : likelihoodMeasure P L ≪ P := withDensity_absolutelyContinuous _ _
  have hg' : (g'.restrictTime t).val = (g.restrictTime t).val := by
    change (timeCut Ω t).indicator g'.val = (timeCut Ω t).indicator g.val
    rw [hg]
  have hShift := W.walshIntegral_likelihood_ae_eq hLm hLpos hM hLb k hC hk W' hW
    (g.restrictTime t) (g'.restrictTime t) hg'
  have hr := k.crossEnergy_ae_eq_integral_crossRate g ht
  filter_upwards [W'.walshProcess_ae_eq g' t, hShift.filter_mono hQP.ae_le,
    (W.walshProcess_ae_eq g t).filter_mono hQP.ae_le, hr.filter_mono hQP.ae_le]
    with ω hWt hshift hW₀ hrate
  rw [hWt, hshift, hW₀, WhiteNoise.shiftedWalshValue]
  apply congrArg (fun r : ℝ => W.walshIntegral.integral (g.restrictTime t) ω - r)
  refine Eq.trans ?_ hrate
  unfold PredictableL2.crossEnergy
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change k.val (ω, z) * (timeCut Ω t).indicator g.val (ω, z) =
    (timeCut Ω t).indicator k.val (ω, z) * (timeCut Ω t).indicator g.val (ω, z)
  by_cases hz : (ω, z) ∈ timeCut Ω t <;> simp [hz]

end SBM
