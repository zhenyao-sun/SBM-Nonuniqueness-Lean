import SBM.RegularizedControlled
import SBM.RegularizedGlobal

open MeasureTheory

namespace SBM

/-- A global regularized mild solution on the supplied white-noise basis
with a bounded predictable multiplier of the regularized noise coefficient.
The given free term can incorporate a prescribed source. -/
theorem WhiteNoise.exists_global_controlled_regularized
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    (d : BoundedPredictableField F) (b : Field Ω)
    (hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hba : ∀ ω t x, |b ω t x| ≤ B) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω +
          driftConvolution (regularizedDriftSource η b u) ω t x := by
  obtain ⟨T, hT, hslab⟩ := W.exists_controlled_regularized_slab hη d b hbm hB hba
  refine d.glue_slabs (fun u t x => ∃ g : PredictableL2 F,
    g.val = regularizedConvolutionIntegrand η u t x ∧
    ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω +
      driftConvolution (regularizedDriftSource η b u) ω t x) ?_ hT hslab
  intro v u t x huv h
  obtain ⟨g, hg, heq⟩ := h
  have hnoise : regularizedConvolutionIntegrand η v t x = regularizedConvolutionIntegrand η u t x := by
    funext z
    by_cases hz : 0 < z.2.1 ∧ z.2.1 < t
    · simp only [regularizedConvolutionIntegrand, huv _ _ _ hz.2.le]
    · simp [regularizedConvolutionIntegrand, convolutionKernel, hz]
  have hdrift (ω : Ω) : driftConvolution (regularizedDriftSource η b v) ω t x =
      driftConvolution (regularizedDriftSource η b u) ω t x := by
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · simp only [regularizedDriftSource, huv _ _ _ hp.2.le]
    · simp [convolutionKernel, hp]
  exact ⟨g, hg.trans hnoise, by simpa only [huv _ _ _ le_rfl, hdrift] using heq⟩

end SBM
