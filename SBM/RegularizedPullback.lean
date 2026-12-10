import SBM.WalshPullback
import SBM.RegularizedGlobal

open MeasureTheory Filter

namespace SBM

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
variable {F : StochasticBasis Ω P} {F' : StochasticBasis Ξ Q}

/-- Transport the regularized mild field by a measure-preserving map
of filtered white-noise spaces. -/
theorem WhiteNoise.regularized_tent_pullback (W : WhiteNoise F) (W' : WhiteNoise F')
    {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hvalue : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ)
    {η : ℝ} (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hzero : ∀ ω x, u ω 0 x = tent x)
    (hM : ∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) :
    let v : Field Ξ := u ∘ ψ
    Measurable[F'.predictable] (fun z : Ξ × SpaceTime => v z.1 z.2.1 z.2.2) ∧
    (∀ p x, v p 0 x = tent x) ∧
    (∀ B : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ B →
      Integrable (fun q => v q p.1 p.2 ^ 2) Q ∧
      (∫ q, v q p.1 p.2 ^ 2 ∂Q) ≤ M) ∧
    ∀ t > 0, ∀ x, ∃ g : PredictableL2 F',
      g.val = regularizedConvolutionIntegrand η v t x ∧
      ∀ᵐ p ∂Q, v p t x = heatFlow tent t x + W'.walshIntegral.integral g p := by
  intro v
  refine ⟨hu.comp (StochasticBasis.measurable_predictableSample hF), fun p x => hzero (ψ p) x, ?_, ?_⟩
  · intro B
    obtain ⟨M, hM₀, hb⟩ := hM B
    refine ⟨M, hM₀, fun p hp => ?_⟩
    have hi : Integrable (fun ω => u ω p.1 p.2 ^ 2) P := (hb p hp).1
    refine ⟨hψ.integrable_comp_of_integrable hi, ?_⟩
    have hmeas : AEStronglyMeasurable (fun ω => u ω p.1 p.2 ^ 2) (Q.map ψ) :=
      hψ.map_eq.symm ▸ hi.aestronglyMeasurable
    have he := integral_map hψ.measurable.aemeasurable hmeas
    rw [hψ.map_eq] at he
    exact he.ge.trans (hb p hp).2
  · intro t ht x
    obtain ⟨g, hg, hEq₀⟩ := hmild t ht x
    have hEq : ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω := hEq₀
    refine ⟨g.pullback hψ hF, ?_, ?_⟩
    · funext z
      change g.val (ψ z.1, z.2) = _
      rw [hg]
      rfl
    · filter_upwards [Tendsto.eventually hψ.quasiMeasurePreserving.tendsto_ae hEq,
        W.walshIntegral_pullback_ae_eq W' hψ hF hvalue g] with p hp hi
      exact hp.trans (congrArg (heatFlow tent t x + ·) hi.symm)

end SBM
