import SBM.RegularizedGridReplay
import SBM.ControlledMildPullback
import SBM.CanonicalAuxiliaryRealization

open MeasureTheory ProbabilityTheory Filter Set

namespace SBM

variable {Ω Ξ Seed : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
variable {F : StochasticBasis Ω P} {F' : StochasticBasis Ξ Q}

namespace RegularizedReplayState

/-- The complete controlled state pulls back along a filtered
measure-preserving realization of the same rectangle noise. -/
noncomputable def pullback {W : WhiteNoise F} {W' : WhiteNoise F'}
    {η : ℝ} {d : BoundedPredictableField F} {d' : BoundedPredictableField F'}
    (U : RegularizedReplayState W η d) {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hW : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ)
    (hd : d'.val = d.val ∘ ψ) : RegularizedReplayState W' η d' where
  control := U.control ∘ ψ
  field := U.field ∘ ψ
  bound := U.bound
  bound_nonneg := U.bound_nonneg
  control_bound p t y := U.control_bound (ψ p) t y
  control_predictable := U.control_predictable.comp (StochasticBasis.measurable_predictableSample hF)
  field_predictable := U.field_predictable.comp (StochasticBasis.measurable_predictableSample hF)
  moments := by
    intro T
    obtain ⟨M, hM₀, hM⟩ := U.moments T
    refine ⟨M, hM₀, fun p hp => ?_⟩
    have hi := (hM p hp).1
    refine ⟨hψ.integrable_comp_of_integrable hi, ?_⟩
    have hm : AEStronglyMeasurable (fun ω => U.field ω p.1 p.2 ^ 2) (Q.map ψ) :=
      hψ.map_eq.symm ▸ hi.aestronglyMeasurable
    have he := integral_map hψ.measurable.aemeasurable hm
    rw [hψ.map_eq] at he
    exact he.ge.trans (hM p hp).2
  mild t ht y := (U.mild t ht y).pullback hψ hF hW hd

variable {ν : Measure Seed} [IsProbabilityMeasure ν]

/-- Pull the canonical replay with its proposal seed back to an
arbitrary white noise with that time-zero seed law. -/
noncomputable def pullback_canonicalAuxiliary (W : WhiteNoise F)
    {η : ℝ} {d : BoundedPredictableField (gaussianNoiseBasis.withAuxiliary ν)}
    {d' : BoundedPredictableField F}
    (U : RegularizedReplayState (canonicalWhiteNoise.withAuxiliary ν) η d)
    {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed) (hSeedLaw : HasLaw seed ν P)
    (hd : d'.val = d.val ∘ W.canonicalAuxiliarySample seed) : RegularizedReplayState W η d' :=
  U.pullback (W.measurePreserving_canonicalAuxiliarySample hseed hSeedLaw)
    (fun _ ht => W.measurable_canonicalAuxiliarySample_filtration hseed hSeedLaw ht)
    (fun _ => EventuallyEq.rfl) hd

end RegularizedReplayState
end SBM
