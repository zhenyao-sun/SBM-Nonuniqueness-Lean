import SBM.RegularizedReplayFreeze
import SBM.RegularizedReplayResponseWeak

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The additive source realized by a regularized replay state. -/
noncomputable abbrev RegularizedReplayState.source {η : ℝ} {d : BoundedPredictableField F}
    (U : RegularizedReplayState W η d) : Field Ω :=
  regularizedDriftSource η U.control U.field

/-- Realize the actual four fields used to bound the effect of later
sources. Each continuation keeps its pre-cut field, while the two upper
envelopes share the original driving noise. -/
theorem RegularizedReplayState.exists_later_response_fields
    {η T s : ℝ} (hη : 0 < η) (hT : 0 < T) (hs : 0 ≤ s)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (Xt Yt : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf))
    (hXt₀ : ∀ x, ∀ᵐ ω ∂P, Xt.field ω 0 x = f x)
    (hYt₀ : ∀ x, ∀ᵐ ω ∂P, Yt.field ω 0 x = f x) :
    ∃ (X Y : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf))
      (Xh Yh : Field Ω),
      PrescribedRegularizedMildOn W η T f (fun ω r x => max (Xt.source ω r x) (X.source ω r x)) Xh ∧
      PrescribedRegularizedMildOn W η T f (fun ω r x => max (Yt.source ω r x) (Y.source ω r x)) Yh ∧
      (∀ ω r x, s < r → X.source ω r x = 0 ∧ Y.source ω r x = 0) ∧
      (∀ r > 0, r ≤ s → ∀ x, ∀ᵐ ω ∂P, Xt.field ω r x = X.field ω r x ∧ Yt.field ω r x = Y.field ω r x) ∧
      ∀ t ∈ Icc 0 T, ∀ x, ∀ᵐ ω ∂P,
        let D := (Xh ω t x - Xt.field ω t x) + (Yh ω t x - Y.field ω t x)
        let k := (regularizedCoeff η (Xh ω t x) - regularizedCoeff η (Xt.field ω t x)) +
          (regularizedCoeff η (Yh ω t x) - regularizedCoeff η (Y.field ω t x))
        0 ≤ D ∧ X.field ω t x - Y.field ω t x - D ≤ Xt.field ω t x - Yt.field ω t x ∧
          0 ≤ k ∧ k ^ 2 ≤ 2 * D := by
  obtain ⟨X, hXc, hX₀, hX⟩ := Xt.exists_freeze hη hs
  obtain ⟨Y, hYc, hY₀, hY⟩ := Yt.exists_freeze hη hs
  have hInitX (x : ℝ) : ∀ᵐ ω ∂P, X.field ω 0 x = f x := ae_of_all _ fun ω => by
    simpa [BoundedPredictableField.freeHeat, heatFlow] using hX₀ ω x
  have hInitY (x : ℝ) : ∀ᵐ ω ∂P, Y.field ω 0 x = f x := ae_of_all _ fun ω => by
    simpa [BoundedPredictableField.freeHeat, heatFlow] using hY₀ ω x
  obtain ⟨Xh, hXm, hXorder⟩ := Xt.exists_source_envelope hη hT hf hBf X hXt₀ hInitX
  obtain ⟨Yh, hYm, hYorder⟩ := Yt.exists_source_envelope hη hT hf hBf Y hYt₀ hInitY
  refine ⟨X, Y, Xh, Yh, hXm, hYm, ?_, fun r hr hrs x => (hX r hr hrs x).and (hY r hr hrs x), ?_⟩
  · intro ω r x hr
    simp [RegularizedReplayState.source, regularizedDriftSource, hXc, hYc, stopControl, hr.not_ge]
  · intro t ht x
    filter_upwards [hXorder t ht x, hYorder t ht x] with ω hX hY
    exact later_response_envelope_bounds hη.le hX.2 hX.1 hY.2 hY.1

end SBM
