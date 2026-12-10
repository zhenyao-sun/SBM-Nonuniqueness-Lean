import SBM.DiscreteSeedWalsh
import SBM.RegularizedPullback

open MeasureTheory Filter

namespace SBM

variable {Ω Seed : Type} [MeasurableSpace Ω] [MeasurableSpace Seed]
variable [Countable Seed] [MeasurableSingletonClass Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Seed} [IsProbabilityMeasure ν]
variable {F : StochasticBasis Ω P}

/-- Pulling back an existing regularized field retains its mild equation,
pointwise moments, and initial data on the space with independent seeds. -/
theorem WhiteNoise.regularized_tent_withDiscreteSeeds (W : WhiteNoise F)
    (hν : ∀ e, ν {e} ≠ 0) {η : ℝ} (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hzero : ∀ ω x, u ω 0 x = tent x)
    (hM : ∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) :
    let v : Field (Ω × Seed) := fun p => u p.1
    let F' := F.withDiscreteSeeds hν
    let W' := W.withDiscreteSeeds hν
    Measurable[F'.predictable] (fun z : (Ω × Seed) × SpaceTime => v z.1 z.2.1 z.2.2) ∧
    (∀ p x, v p 0 x = tent x) ∧
    (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
      Integrable (fun q => v q p.1 p.2 ^ 2) (P.prod ν) ∧
      (∫ q, v q p.1 p.2 ^ 2 ∂(P.prod ν)) ≤ M) ∧
    ∀ t > 0, ∀ x, ∃ g : PredictableL2 F',
      g.val = regularizedConvolutionIntegrand η v t x ∧
      ∀ᵐ p ∂(P.prod ν), v p t x = heatFlow tent t x + W'.walshIntegral.integral g p :=
  W.regularized_tent_pullback (W.withDiscreteSeeds hν)
    (measurePreserving_fst (μ := P) (ν := ν)) (F.measurable_seedFst hν)
    (fun _ => ae_eq_refl _) u hu hzero hM hmild

end SBM
