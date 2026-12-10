import SBM.RegularizedDrift

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]

/-- Restricting Lebesgue time to a positive-time slab gives a measure
dominated by the common noise intensity. -/
theorem slabIntensity_le {s t : ℝ} (hs : 0 ≤ s) :
    ((volume : Measure ℝ).restrict (Ioc s t)).prod (volume : Measure ℝ) ≤ intensity := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono (prod_mono (fun _ hr => hs.trans_lt hr.1) subset_rfl) le_rfl

/-- A samplewise agreement of controls and a fixed-site almost-sure
agreement of positive-time fields transport the entire drift source
in the product measure used by the Walsh construction. -/
theorem regularizedSource_ae_of_pointwise (η : ℝ) (b c u v : Field Ω)
    (hb : Measurable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hv : Measurable (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (hControl : ∀ᵐ ω ∂P, ∀ r x, b ω r x = c ω r x)
    (hField : ∀ r > 0, ∀ x, (fun ω => u ω r x) =ᵐ[P] fun ω => v ω r x) :
    (fun z : Ω × SpaceTime => regularizedDriftSource η b u z.1 z.2.1 z.2.2) =ᵐ[noiseProductMeasure P]
      fun z => regularizedDriftSource η c v z.1 z.2.1 z.2.2 := by
  have hSource (B U : Ω × SpaceTime → ℝ) (hB : Measurable B) (hU : Measurable U) :
      Measurable (fun z => B z * regularizedCoeff η (U z)) :=
    hB.mul ((Real.continuous_sqrt.measurable.comp ((hU.max measurable_const).add_const η)).sub_const _)
  have he : MeasurableSet {z : Ω × SpaceTime |
      regularizedDriftSource η b u z.1 z.2.1 z.2.2 = regularizedDriftSource η c v z.1 z.2.1 z.2.2} :=
    measurableSet_eq_fun (hSource _ _ hb hu) (hSource _ _ hc hv)
  apply (Measure.ae_prod_iff_ae_ae (μ := P) (ν := intensity) he).2
  have hh : ∀ᵐ ω ∂P, ∀ᵐ p ∂intensity, u ω p.1 p.2 = v ω p.1 p.2 := by
    apply (Measure.ae_ae_comm (μ := P) (ν := intensity)
      (p := fun ω p => u ω p.1 p.2 = v ω p.1 p.2) (measurableSet_eq_fun hu hv)).2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume)
      (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact hField p.1 hp.1 p.2
  filter_upwards [hControl, hh] with ω hω hf
  filter_upwards [hf] with p hp
  simp only [regularizedDriftSource, hω, hp]

omit [SFinite P] in
/-- Product-measure equality transports all deterministically tested
source increments on positive-time intervals. -/
theorem testedSourcePrimitive_ae_of_product {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (source alternative : Field Ω)
    (h : (fun z : Ω × SpaceTime => source z.1 z.2.1 z.2.2) =ᵐ[noiseProductMeasure P]
      fun z => alternative z.1 z.2.1 z.2.2) (φ : ℝ → ℝ) :
    (fun ω => ∫ r in s..t, ∫ x, φ x * source ω r x) =ᵐ[P]
      fun ω => ∫ r in s..t, ∫ x, φ x * alternative ω r x := by
  let slab := (volume.restrict (Ioc s t)).prod (volume : Measure ℝ)
  have hSlab : slab ≤ intensity := slabIntensity_le hs
  have hEq := Measure.ae_ae_eq_curry_of_prod h
  filter_upwards [hEq] with ω hω
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (hω.filter_mono (ae_mono hSlab))] with r hr
  exact integral_congr_ae (hr.mono fun x hx => by
    change source ω r x = alternative ω r x at hx
    simp only [hx])

end SBM
