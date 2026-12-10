import SBM.PredictableFixedPoint

open MeasureTheory Filter Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Pointwise first-moment control makes a spatially tested field
integrable at each fixed time and for almost every time in a bounded
interval. It also makes the time-integrated pairing integrable. -/
theorem ae_integrable_testedField_on_of_firstMoment (u : Field Ω)
    (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {T M : ℝ} (hT : 0 ≤ T) {A : Set ℝ} (hA : Ioc 0 T ⊆ A)
    (hU : ∀ p : SpaceTime, p.1 ∈ A → Integrable (fun ω => u ω p.1 p.2) P ∧
      (∫ ω, |u ω p.1 p.2| ∂P) ≤ M)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφI : Integrable φ) :
    (∀ t ∈ A, ∀ᵐ ω ∂P, Integrable (fun x => φ x * u ω t x)) ∧
      (∀ᵐ ω ∂P, (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Integrable (fun x => φ x * u ω t x)) ∧
        IntervalIntegrable (fun t => ∫ x, φ x * u ω t x) volume 0 T) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let V (t : ℝ) (z : ℝ × Ω) := φ z.1 * u z.2 t z.1
  have hV (t : ℝ) : Measurable (V t) := (hφ.comp measurable_fst).mul
    (hu.comp (measurable_snd.prodMk ((measurable_const (a := t)).prodMk measurable_fst)))
  have hBound (t : ℝ) (ht : t ∈ A) (x : ℝ) : (∫ ω, ‖V t (x, ω)‖ ∂P) ≤ |φ x| * M := by
    simp only [V, Real.norm_eq_abs, abs_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hU (t, x) ht).2 (abs_nonneg _)
  have hVi (t : ℝ) (ht : t ∈ A) : Integrable (V t) ((volume : Measure ℝ).prod P) := by
    apply (integrable_prod_iff (hV t).aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun x => ((hU (t, x) ht).1).const_mul (φ x)), ?_⟩
    apply (hφI.abs.mul_const M).mono' (hV t).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hBound t ht x
  refine ⟨fun t ht => (integrable_prod_iff ((hV t).comp measurable_swap).aestronglyMeasurable).mp (hVi t ht).swap |>.1, ?_⟩
  let H (a : ℝ × (ℝ × Ω)) := V a.1 a.2
  have hH : Measurable H := (hφ.comp measurable_snd.fst).mul
    (hu.comp (measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst)))
  have hHI : Integrable H (μ.prod ((volume : Measure ℝ).prod P)) := by
    letI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    apply (integrable_prod_iff hH.aestronglyMeasurable).2
    have htime : ∀ᵐ t ∂μ, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
    refine ⟨htime.mono (fun t ht => hVi t (hA ht)), ?_⟩
    let B := (∫ x, |φ x|) * M
    apply (integrable_const B).mono' hH.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [htime] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), integral_prod _ (hVi t (hA ht)).norm]
    refine (integral_mono (hVi t (hA ht)).norm.integral_prod_left (hφI.abs.mul_const M) (hBound t (hA ht))).trans_eq ?_
    exact integral_mul_const _ _
  have hAssoc := measurePreserving_prodAssoc μ (volume : Measure ℝ) P
  let J (a : (ℝ × ℝ) × Ω) := H (a.1.1, a.1.2, a.2)
  have hJ : Integrable J ((μ.prod (volume : Measure ℝ)).prod P) := hAssoc.integrable_comp_of_integrable hHI
  have hJm : Measurable J := hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hΩ := ((integrable_prod_iff (hJm.comp measurable_swap).aestronglyMeasurable).mp hJ.swap).1
  filter_upwards [hΩ] with ω hω
  have hm : Measurable (fun a : ℝ × ℝ => J (a, ω)) :=
    hJm.comp (measurable_id.prodMk (measurable_const (a := ω)))
  refine ⟨((integrable_prod_iff hm.aestronglyMeasurable).mp hω).1, ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hω.integral_prod_left

/-- First-moment control up to a horizon also gives test integrability
at all deterministic observation times up to that horizon. -/
theorem ae_integrable_testedField_of_firstMoment (u : Field Ω)
    (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {T M : ℝ} (hT : 0 ≤ T)
    (hU : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => u ω p.1 p.2) P ∧
      (∫ ω, |u ω p.1 p.2| ∂P) ≤ M)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφI : Integrable φ) :
    (∀ t ≤ T, ∀ᵐ ω ∂P, Integrable (fun x => φ x * u ω t x)) ∧
      (∀ᵐ ω ∂P, (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Integrable (fun x => φ x * u ω t x)) ∧
        IntervalIntegrable (fun t => ∫ x, φ x * u ω t x) volume 0 T) :=
  ae_integrable_testedField_on_of_firstMoment u hu hT (A := Iic T) (fun _ hp => hp.2) hU hφ hφI

end SBM
