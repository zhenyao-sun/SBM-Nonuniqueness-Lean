import SBM.RegularizedReplaySourceOrder

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Changing a prescribed source after the horizon leaves the
actual Walsh mild equations on the horizon unchanged. -/
theorem PrescribedRegularizedMildOn.congr_source_on_horizon
    {η T : ℝ} {f : ℝ → ℝ} {b c u : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbc : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≤ T → b z.1 z.2.1 z.2.2 = c z.1 z.2.1 z.2.2) :
    PrescribedRegularizedMildOn W η T f c u := by
  have hEq := Measure.ae_ae_of_ae_prod hbc
  refine ⟨U.predictable,U.initial,U.moments,?_⟩
  intro t ht x
  obtain ⟨g,hg,hM⟩ := U.mild t ht x
  refine ⟨g,hg,?_⟩
  filter_upwards [hM,hEq] with ω hh hω
  have hD : driftConvolution b ω t x = driftConvolution c ω t x := by
    apply integral_congr_ae
    have hw : ∀ᵐ z ∂intensity, z.1 ≤ T → b ω z.1 z.2 = c ω z.1 z.2 := hω
    filter_upwards [hw] with z hz
    by_cases hPos : 0 < z.1 ∧ z.1 < t
    · rw [hz (hPos.2.le.trans ht.2)]
    · simp [convolutionKernel,hPos]
  rwa [hD] at hh

/-- Restrict a prescribed equation to any shorter nonnegative time horizon. -/
theorem PrescribedRegularizedMildOn.restrict_horizon
    {η T S : ℝ} {f : ℝ → ℝ} {b u : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (hST : S ≤ T) :
    PrescribedRegularizedMildOn W η S f b u := by
  obtain ⟨C,hC,hU⟩ := U.moments
  exact ⟨U.predictable,U.initial,⟨C,hC,fun t ht y => hU t ⟨ht.1,ht.2.trans hST⟩ y⟩,
    fun t ht x => U.mild t ⟨ht.1,ht.2.trans hST⟩ x⟩

end SBM
