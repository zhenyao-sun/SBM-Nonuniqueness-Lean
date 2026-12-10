import SBM.AuxiliaryNoiseProduct
import SBM.RegularizedPullback

open MeasureTheory Filter

namespace SBM

variable {Ω Seed : Type} [MeasurableSpace Ω] [MeasurableSpace Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Seed} [IsProbabilityMeasure ν]
variable {F : StochasticBasis Ω P}

/-- The actual regularized tent field extends to a completed product
with arbitrary independent sampling randomness. -/
theorem WhiteNoise.regularized_tent_withAuxiliary (W : WhiteNoise F) {η : ℝ} (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hzero : ∀ ω x, u ω 0 x = tent x)
    (hM : ∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) :
    let v : Field (AuxiliarySample P ν) := u ∘ auxiliaryFst
    let F' := F.withAuxiliary ν
    let W' := W.withAuxiliary ν
    Measurable[F'.predictable] (fun z : AuxiliarySample P ν × SpaceTime => v z.1 z.2.1 z.2.2) ∧
    (∀ p x, v p 0 x = tent x) ∧
    (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
      Integrable (fun q => v q p.1 p.2 ^ 2) (auxiliaryMeasure P ν) ∧
      (∫ q, v q p.1 p.2 ^ 2 ∂(auxiliaryMeasure P ν)) ≤ M) ∧
    ∀ t > 0, ∀ x, ∃ g : PredictableL2 F',
      g.val = regularizedConvolutionIntegrand η v t x ∧
      ∀ᵐ p ∂(auxiliaryMeasure P ν), v p t x = heatFlow tent t x + W'.walshIntegral.integral g p :=
  W.regularized_tent_pullback (W.withAuxiliary ν) measurePreserving_auxiliary_fst
    (fun t _ => F.measurable_auxiliary_fst_filtration t) (fun _ => ae_eq_refl _) u hu hzero hM hmild

end SBM
