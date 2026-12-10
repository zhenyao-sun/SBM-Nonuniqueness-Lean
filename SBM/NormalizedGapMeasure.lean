import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped ENNReal Classical

namespace SBM

/-- The normalized positive spatial density on the selected event.
The exceptional sections with nonfinite or zero mass carry zero
measure, so the total mass is globally at most one. -/
noncomputable def normalizedGapMeasure {Ω : Type} (g : Ω → ℝ → ℝ) (E : Set Ω) (ω : Ω) :
    Measure ℝ :=
  let ν := volume.withDensity (fun x => ENNReal.ofReal (g ω x))
  if ω ∈ E ∧ ν univ ∈ Ioo 0 ∞ then (ν univ)⁻¹ • ν else 0

theorem measurable_normalizedGapMeasure {Ω : Type} [MeasurableSpace Ω]
    {g : Ω → ℝ → ℝ} (hg : Measurable (fun p : Ω × ℝ => g p.1 p.2))
    {E : Set Ω} (hE : MeasurableSet E) : Measurable (normalizedGapMeasure g E) := by
  let ν (ω : Ω) := volume.withDensity (fun x => ENNReal.ofReal (g ω x))
  have hν (s : Set ℝ) (hs : MeasurableSet s) : Measurable (fun ω => ν ω s) := by
    simp_rw [ν, withDensity_apply _ hs]
    exact hg.ennreal_ofReal.lintegral_prod_right
  have hP : MeasurableSet {ω | ω ∈ E ∧ ν ω univ ∈ Ioo 0 ∞} :=
    hE.inter ((hν univ MeasurableSet.univ) measurableSet_Ioo)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  change Measurable (fun ω => (if ω ∈ E ∧ ν ω univ ∈ Ioo 0 ∞
    then (ν ω univ)⁻¹ • ν ω else (0 : Measure ℝ)) s)
  simp_rw [apply_ite (fun μ : Measure ℝ => μ s), Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply]
  exact (((hν univ MeasurableSet.univ).inv).mul (hν s hs)).ite hP measurable_const

theorem normalizedGapMeasure_univ_le {Ω : Type} (g : Ω → ℝ → ℝ) (E : Set Ω) (ω : Ω) :
    normalizedGapMeasure g E ω univ ≤ 1 := by
  dsimp only [normalizedGapMeasure]
  split
  · rename_i h
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.2.1.ne' h.2.2.ne]
  · simp

/-- On a positive integrable section the normalized measure gives
exactly the scalar spatial pairing divided by the physical mass. -/
theorem integral_normalizedGapMeasure {Ω : Type}
    {g : Ω → ℝ → ℝ} {E : Set Ω} {ω : Ω} (hω : ω ∈ E)
    (hg : Measurable (g ω)) (hgi : Integrable (g ω)) (hg₀ : ∀ x, 0 ≤ g ω x)
    (hm : 0 < ∫ x, g ω x) (φ : ℝ → ℝ) :
    (∫ x, φ x ∂normalizedGapMeasure g E ω) =
      (∫ x, φ x * g ω x) / ∫ x, g ω x := by
  let ν := volume.withDensity (fun x => ENNReal.ofReal (g ω x))
  have hν : ν univ = ENNReal.ofReal (∫ x, g ω x) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg₀)]
  have hνm : ν univ ∈ Ioo 0 ∞ := by
    rw [hν]
    exact ⟨ENNReal.ofReal_pos.mpr hm, ENNReal.ofReal_lt_top⟩
  change (∫ x, φ x ∂(if ω ∈ E ∧ ν univ ∈ Ioo 0 ∞ then (ν univ)⁻¹ • ν else 0)) = _
  rw [if_pos ⟨hω, hνm⟩, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hν,
    ENNReal.toReal_ofReal hm.le]
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hg₀ _), smul_eq_mul, div_eq_inv_mul]
  exact congrArg (fun r => (∫ x, g ω x)⁻¹ * r) (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _))

/-- A spatial test integrable against the gap density remains
integrable after restriction to a selected positive-mass section
and normalization. -/
theorem integrable_normalizedGapMeasure {Ω : Type}
    {g : Ω → ℝ → ℝ} {E : Set Ω} {ω : Ω}
    (hg : Measurable (g ω)) (hg₀ : ∀ x, 0 ≤ g ω x)
    {φ : ℝ → ℝ} (hφ : Integrable (fun x => φ x * g ω x)) :
    Integrable φ (normalizedGapMeasure g E ω) := by
  let ν := volume.withDensity (fun x => ENNReal.ofReal (g ω x))
  have hν : Integrable φ ν := by
    apply (integrable_withDensity_iff hg.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    simpa only [ENNReal.toReal_ofReal (hg₀ _)] using hφ
  classical
  change Integrable φ (if ω ∈ E ∧ ν univ ∈ Ioo 0 ∞ then (ν univ)⁻¹ • ν else 0)
  by_cases h : ω ∈ E ∧ ν univ ∈ Ioo 0 ∞
  · rw [if_pos h]
    exact hν.smul_measure (ENNReal.inv_ne_top.mpr h.2.1.ne')
  · rw [if_neg h]
    exact integrable_zero_measure

end SBM
