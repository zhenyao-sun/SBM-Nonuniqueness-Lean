import SBM.RegularizedReplayComparison

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The mild equation only uses the equivalence class of the prescribed
source in the product measure of samples and positive spacetime. -/
theorem PrescribedRegularizedMildOn.congr_source
    {η T : ℝ} {f : ℝ → ℝ} {b c u : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbc : (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) =ᵐ[noiseProductMeasure P]
      fun z => c z.1 z.2.1 z.2.2) :
    PrescribedRegularizedMildOn W η T f c u := by
  have hbM := hb.mono F.predictable_le le_rfl
  have hcM := hc.mono F.predictable_le le_rfl
  have hEq := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hbM hcM)).1 hbc
  refine ⟨U.predictable, U.initial, U.moments, fun t ht x => ?_⟩
  obtain ⟨g, hg, he⟩ := U.mild t ht x
  refine ⟨g, hg, ?_⟩
  filter_upwards [he, hEq] with ω hu hω
  have hD : driftConvolution b ω t x = driftConvolution c ω t x := by
    apply integral_congr_ae
    filter_upwards [hω] with p hp
    rw [hp]
  rwa [hD] at hu

/-- Product-almost-everywhere source order suffices. The maximum source
agrees with the upper source in every mild identity and is pointwise
ordered, so lattice sampling never uses exceptional sections. -/
theorem PrescribedRegularizedMildOn.compare_sources_ae
    {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {f g : ℝ → ℝ} {Lf Lg : ℝ≥0} (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg) (hfg : ∀ x, g x ≤ f x)
    {b c u v : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (V : PrescribedRegularizedMildOn W η T g c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hFourB : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => b ω p.1 p.2 ^ 4) P ∧ (∫ ω, b ω p.1 p.2 ^ 4 ∂P) ≤ B)
    (hFourC : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => c ω p.1 p.2 ^ 4) P ∧ (∫ ω, c ω p.1 p.2 ^ 4 ∂P) ≤ C)
    (hbc : ∀ᵐ z ∂noiseProductMeasure P, c z.1 z.2.1 z.2.2 ≤ b z.1 z.2.1 z.2.2) :
    ∀ t ∈ Icc 0 T, ∀ x, (fun ω => v ω t x) ≤ᵐ[P] fun ω => u ω t x := by
  let d : Field Ω := fun ω t x => max (b ω t x) (c ω t x)
  have hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2) := hb.max hc
  have hEq : (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) =ᵐ[noiseProductMeasure P]
      fun z => d z.1 z.2.1 z.2.2 := hbc.mono fun _ h => (max_eq_left h).symm
  have hFourD (p : SpaceTime) (hp : p.1 ∈ Icc 0 T) := max_source_fourth_moment
    (hb.mono F.predictable_le le_rfl) (hc.mono F.predictable_le le_rfl) p (hFourB p hp) (hFourC p hp)
  exact (U.congr_source hb hd hEq).compare_sources hη hT hf hg hBf hBg hfg V hd hc
    (add_nonneg hB hC) hC hFourD hFourC (fun ω t x => le_max_right (b ω t x) (c ω t x))

end SBM
