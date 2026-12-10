import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open Set MeasureTheory

namespace SBM

private noncomputable def signedTestMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (D ω))

private theorem signedTestMass_finite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {D : Ω → ℝ} (hD : Integrable (fun ω ↦ max (D ω) 0) μ) :
    IsFiniteMeasure (signedTestMass μ D) := by
  apply isFiniteMeasure_withDensity
  have h := (lintegral_ofReal_ne_top_iff_integrable hD.aestronglyMeasurable
    (ae_of_all μ fun ω ↦ le_max_right (D ω) 0)).mpr hD
  have heq (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr]
    · rw [max_eq_right hr, ENNReal.ofReal_eq_zero.mpr hr, ENNReal.ofReal_zero]
  simpa only [heq] using h

private theorem integral_signedTestMass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {D : Ω → ℝ} (hD : AEMeasurable D μ) (f : Ω → ℝ) :
    (∫ ω, f ω ∂signedTestMass μ D) = ∫ ω, f ω * max (D ω) 0 ∂μ := by
  rw [signedTestMass, integral_withDensity_eq_integral_toReal_smul₀ hD.ennreal_ofReal
    (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm]

private theorem integral_test_eq_sub_pushforward {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {D : Ω → ℝ}
    (hD : Integrable D μ) {obs : Ω → X} (hobs : Measurable obs)
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖g (obs ω)‖ ≤ C) :
    (∫ ω, g (obs ω) * D ω ∂μ) =
      (∫ y, g y ∂(signedTestMass μ D).map obs) -
        ∫ y, g y ∂(signedTestMass μ (-D)).map obs := by
  rw [integral_map hobs.aemeasurable hg.aestronglyMeasurable,
    integral_map hobs.aemeasurable hg.aestronglyMeasurable,
    integral_signedTestMass hD.aemeasurable, integral_signedTestMass hD.neg.aemeasurable]
  have hm := (hg.comp hobs).aestronglyMeasurable (μ := μ)
  have hpos : Integrable (fun ω ↦ g (obs ω) * max (D ω) 0) μ :=
    hD.pos_part.bdd_mul' hm hC
  have hneg : Integrable (fun ω ↦ g (obs ω) * max ((-D) ω) 0) μ :=
    hD.neg_part.bdd_mul' hm hC
  rw [← integral_sub hpos hneg]
  apply integral_congr_ae
  exact ae_of_all μ fun ω ↦ by
    change g (obs ω) * D ω =
      g (obs ω) * max (D ω) 0 - g (obs ω) * max (-D ω) 0
    rw [← mul_sub]
    congr 1
    by_cases h : 0 ≤ D ω
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),
        zero_sub, neg_neg]

/-- Finite bounded continuous cylinder tests determine the signed
expectation against every bounded measurable test of the full observation
family. The two positive measures obtained from the integrable signed
weight agree on every finite projection, hence on the cylinder σ-algebra. -/
theorem integral_mul_eq_zero_of_finite_continuous_cylinders {Ω ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → ℝ} (hD : Integrable D μ)
    (obs : Ω → ι → ℝ) (hobs : Measurable obs)
    (h : ∀ (J : Finset ι) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ ω, G (J.restrict (obs ω)) * D ω ∂μ = 0)
    {g : Ω → ℝ} (hg : Measurable[MeasurableSpace.comap obs inferInstance] g)
    {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ C) : ∫ ω, g ω * D ω ∂μ = 0 := by
  let μpos := signedTestMass μ D
  let μneg := signedTestMass μ (-D)
  letI : IsFiniteMeasure μpos := signedTestMass_finite hD.pos_part
  letI : IsFiniteMeasure μneg := signedTestMass_finite (by simpa using hD.neg_part)
  let P (J : Finset ι) := μpos.map (J.restrict ∘ obs)
  have hpos : IsProjectiveLimit (μpos.map obs) P := by
    intro J
    have hJ : Measurable (J.restrict : (ι → ℝ) → (J → ℝ)) :=
      measurable_pi_lambda _ (fun _ ↦ measurable_pi_apply _)
    exact Measure.map_map hJ hobs
  have hneg : IsProjectiveLimit (μneg.map obs) P := by
    intro J
    have hJ : Measurable (J.restrict : (ι → ℝ) → (J → ℝ)) :=
      measurable_pi_lambda _ (fun _ ↦ measurable_pi_apply _)
    rw [Measure.map_map hJ hobs]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro G
    have hG := integral_test_eq_sub_pushforward hD (hJ.comp hobs) G.continuous.measurable
      (ae_of_all μ fun ω ↦ BoundedContinuousFunction.norm_coe_le_norm G (J.restrict (obs ω)))
    change (∫ ω, G (J.restrict (obs ω)) * D ω ∂μ) = _ at hG
    rw [h J G] at hG
    exact (sub_eq_zero.mp hG.symm).symm
  have heq := hpos.unique hneg
  obtain ⟨G, hG, rfl⟩ := hg.exists_eq_measurable_comp
  have hres := integral_test_eq_sub_pushforward hD hobs hG hC
  change _ = (∫ y, G y ∂μpos.map obs) - ∫ y, G y ∂μneg.map obs at hres
  rw [heq, sub_self] at hres
  exact hres

end SBM
