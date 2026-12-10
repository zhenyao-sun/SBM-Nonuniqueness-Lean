import SBM.RegularizedFrozenReplayMass

open MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Bounded spatial tests of a frozen replay have the exact conditional
heat pairing with the random earlier field. -/
theorem RegularizedReplayState.condExp_spatial_test_after_freeze
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a s t A : ℝ} (hs : 0 < s) (has : a ≤ s) (hst : s < t)
    (hControl : ∀ ω r x, a < r → U.control ω r x = 0)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPosS : ∀ ω x, 0 ≤ U.field ω s x) (hPosT : ∀ ω x, 0 ≤ U.field ω t x)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hφB : ∀ x, |φ x| ≤ B) :
    P[(fun ω => ∫ x, φ x * U.field ω t x) | F.filtration s] =ᵐ[P]
      fun ω => ∫ x, heatFlow φ (t - s) x * U.field ω s x := by
  have hSupp' (ω : Ω) (r y : ℝ) (hr : 0 < r)
      (hn : (r, y) ∉ Ioc 0 t ×ˢ Icc (-A) A) : U.control ω r y = 0 :=
    hSupp ω r y hr (fun hp => hn ⟨⟨hp.1.1, hp.1.2.trans (has.trans hst.le)⟩, hp.2⟩)
  exact condExp_spatialTest_of_heat F.filtration s
    (U.integrable_spatial_field hη hf hfI hBf (hs.trans hst) hSupp hPosT)
    (U.integrable_spatial_field hη hf hfI hBf hs hSupp hPosS)
    (F.measurable_predictable_section U.field_predictable s) (fun p => hPosS p.1 p.2)
    (sub_pos.mpr hst) (U.condExp_heatFlow_after_freeze hη hf hBf hs has hst hControl hSupp')
    hφ hφB

end SBM
