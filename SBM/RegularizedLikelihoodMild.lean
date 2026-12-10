import SBM.ShiftedWalshIntegral
import SBM.RegularizedDrift
import SBM.LikelihoodMomentBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

/-- Under the stopped likelihood the original regularized field
satisfies the mild equation driven by the shifted white noise,
with the predictable correction as its drift multiplier. -/
theorem WhiteNoise.regularized_mild_under_likelihood
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {L : Ω → ℝ} (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    [IsProbabilityMeasure (likelihoodMeasure P L)]
    {M : ℝ} (hM : 0 ≤ M) (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    (k : PredictableL2 F) {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2)
    (W' : WhiteNoise (F.ofLikelihood hLm hLpos))
    (hW : ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator)
    (η : ℝ) (u d : Field Ω)
    (hmild : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = d ω t x + W.walshIntegral.integral g ω) :
    ∀ t > 0, ∀ x, ∃ g' : PredictableL2 (F.ofLikelihood hLm hLpos),
      g'.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂likelihoodMeasure P L, u ω t x = d ω t x + W'.walshIntegral.integral g' ω +
        driftConvolution (regularizedDriftSource η (fun ω s y => k.val (ω, s, y)) u) ω t x := by
  intro t ht x
  obtain ⟨g, hg, he⟩ := hmild t ht x
  let Q := likelihoodMeasure P L
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  let g' : PredictableL2 (F.ofLikelihood hLm hLpos) :=
    { val := g.val
      predictable := g.predictable
      squareIntegrable := (g.squareIntegrable.smul_measure ENNReal.ofReal_ne_top).mono_measure
        (noiseProductMeasure_le_smul (likelihoodMeasure_le_smul hLb)) }
  have hshift := W.walshIntegral_likelihood_ae_eq hLm hLpos hM hLb k hC hk W' hW g g' rfl
  refine ⟨g', hg, ?_⟩
  filter_upwards [he.filter_mono hQP.ae_le, hshift.filter_mono hQP.ae_le] with ω hω hshiftω
  have hconv : (∫ p, k.val (ω, p) * g.val (ω, p) ∂intensity) =
      driftConvolution (regularizedDriftSource η (fun ω s y => k.val (ω, s, y)) u) ω t x := by
    unfold driftConvolution regularizedDriftSource
    simp only [hg, regularizedConvolutionIntegrand]
    congr with p
    ring
  rw [hω, hshiftω, WhiteNoise.shiftedWalshValue, ← hconv]
  ring

end SBM
