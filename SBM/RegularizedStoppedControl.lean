import SBM.RegularizedControlledGlobal
import SBM.PredictableStopping

open MeasureTheory ProbabilityTheory Set

namespace SBM

/-- Restrict a multiplier to the stochastic interval through a given
stopping time. The left endpoint is inherited from the multiplier. -/
noncomputable def stopControl {Ω : Type} (τ : Ω → ℝ) (b : Field Ω) : Field Ω :=
  fun ω t x => if t ≤ τ ω then b ω t x else 0

theorem StochasticBasis.predictable_stopControl {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (F : StochasticBasis Ω P) {τ : Ω → ℝ}
    (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (b : Field Ω) (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2)) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => stopControl τ b z.1 z.2.1 z.2.2) :=
  Measurable.ite (F.predictable_throughStoppingTime hτ hτ₀) hb measurable_const

/-- The regularized mild equation with a bounded predictable stopped
multiplier has a solution on the same white-noise basis. -/
theorem WhiteNoise.exists_global_stopped_controlled_regularized
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    (d : BoundedPredictableField F) {τ : Ω → ℝ}
    (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω) (b : Field Ω)
    (hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hba : ∀ ω t x, |b ω t x| ≤ B) :
    ∃ u : Field Ω, Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω +
          driftConvolution (regularizedDriftSource η (stopControl τ b) u) ω t x := by
  refine W.exists_global_controlled_regularized hη d (stopControl τ b)
    (F.predictable_stopControl hτ hτ₀ b hbm) hB (fun ω t x => ?_)
  unfold stopControl
  split
  · exact hba ω t x
  · simpa only [abs_zero] using hB

end SBM
