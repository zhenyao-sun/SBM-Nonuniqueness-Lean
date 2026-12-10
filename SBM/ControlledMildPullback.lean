import SBM.WalshPullback
import SBM.RegularizedStoppedMild

open MeasureTheory Filter

namespace SBM

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
variable {F : StochasticBasis Ω P} {F' : StochasticBasis Ξ Q}

/-- An exact controlled mild identity transports along a filtered
measure-preserving map that identifies the rectangle noises. -/
theorem ControlledMildAt.pullback {W : WhiteNoise F} {W' : WhiteNoise F'}
    {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hvalue : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ)
    {η t x : ℝ} {d : BoundedPredictableField F} {d' : BoundedPredictableField F'}
    (hd : d'.val = d.val ∘ ψ) {b u : Field Ω}
    (h : ControlledMildAt W η d b u t x) :
    ControlledMildAt W' η d' (b ∘ ψ) (u ∘ ψ) t x := by
  obtain ⟨g, hg, hEq₀⟩ := h
  have hEq : ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω +
      driftConvolution (regularizedDriftSource η b u) ω t x := hEq₀
  refine ⟨g.pullback hψ hF, ?_, ?_⟩
  · funext z
    change g.val (ψ z.1, z.2) = _
    rw [hg]
    rfl
  · filter_upwards [Tendsto.eventually hψ.quasiMeasurePreserving.tendsto_ae hEq,
      W.walshIntegral_pullback_ae_eq W' hψ hF hvalue g] with p hp hpI
    rw [hd, Function.comp_apply, hpI]
    exact hp

end SBM
