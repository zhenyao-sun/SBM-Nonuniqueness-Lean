import SBM.RegularizedReplayFourFields

open MeasureTheory Set

namespace SBM

/-- Once the frozen controls have stopped, the four-field response
receives exactly the negative part of the terminal positive-sign
source and the positive part of the terminal negative-sign source. -/
theorem later_response_source_eq {b c s t : ℝ} (hs : s = 0) (ht : t = 0) :
    (max b s - b) + (max c t - t) = max (-b) 0 + max c 0 := by
  rw [hs, ht, sub_zero]
  have h : max b 0 - b = max (-b) 0 := by
    by_cases hb : 0 ≤ b
    · simp [max_eq_left hb, max_eq_right (neg_nonpos.mpr hb)]
    · simp [max_eq_right (le_of_not_ge hb), max_eq_left (neg_nonneg.mpr (le_of_not_ge hb))]
  rw [h]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The realized replay source is predictable. -/
theorem RegularizedReplayState.source_predictable
    {η : ℝ} {d : BoundedPredictableField F} (U : RegularizedReplayState W η d) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => U.source z.1 z.2.1 z.2.2) :=
  predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable

/-- Source test integrability for both maximum-source envelopes on the
original sample-space and time-space product. -/
theorem RegularizedReplayState.integrable_max_source
    {η : ℝ} {d : BoundedPredictableField F} (U V : RegularizedReplayState W η d)
    (hU : Integrable (fun z : Ω × SpaceTime => U.source z.1 z.2.1 z.2.2) (noiseProductMeasure P))
    (hV : Integrable (fun z : Ω × SpaceTime => V.source z.1 z.2.1 z.2.2) (noiseProductMeasure P)) :
    Integrable (fun z : Ω × SpaceTime => max (U.source z.1 z.2.1 z.2.2) (V.source z.1 z.2.1 z.2.2))
      (P.prod intensity) :=
  hU.sup hV

end SBM
