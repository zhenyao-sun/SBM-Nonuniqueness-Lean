import SBM.NormalizedGapMeasure
import SBM.FrozenParabolicTest

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- Recover the integrable physical weighted gap from an integrable
test of its normalized probability measure. -/
theorem integrable_mul_of_normalizedGapMeasure {Ω : Type}
    {g : Ω → ℝ → ℝ} {E : Set Ω} {ω : Ω} (hω : ω ∈ E)
    (hg : Measurable (g ω)) (hgi : Integrable (g ω)) (hg₀ : ∀ x, 0 ≤ g ω x)
    (hm : 0 < ∫ x, g ω x) {φ : ℝ → ℝ} (hφ : Integrable φ (normalizedGapMeasure g E ω)) :
    Integrable (fun x => φ x * g ω x) := by
  let ν := volume.withDensity (fun x => ENNReal.ofReal (g ω x))
  have hν : ν univ = ENNReal.ofReal (∫ x, g ω x) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg₀)]
  have hνm : ν univ ∈ Ioo 0 ∞ := by
    rw [hν]
    exact ⟨ENNReal.ofReal_pos.mpr hm, ENNReal.ofReal_lt_top⟩
  have he : normalizedGapMeasure g E ω = (ν univ)⁻¹ • ν := by
    classical
    unfold normalizedGapMeasure
    exact if_pos ⟨hω, hνm⟩
  rw [he, integrable_smul_measure (ENNReal.inv_ne_zero.mpr hνm.2.ne)
    (ENNReal.inv_ne_top.mpr hνm.1.ne')] at hφ
  have hI := (integrable_withDensity_iff_integrable_smul' hg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hφ
  simpa only [ENNReal.toReal_ofReal (hg₀ _), smul_eq_mul, mul_comm] using hI

/-- The normalized quadratic screen gives the exact second-moment
hypothesis for entropy after the physical slab is rescaled. -/
theorem rescaled_gap_second_of_normalized
    {Ω : Type} {u v : Ω → ℝ → ℝ} {E : Set Ω} {ω : Ω} (hω : ω ∈ E)
    (hg : Measurable (fun x => u ω x - v ω x))
    (hgi : Integrable (fun x => u ω x - v ω x)) (ho : ∀ x, v ω x ≤ u ω x)
    (hM : 0 < ∫ x, u ω x - v ω x)
    {m : ℝ} (hm : 0 < m) (center : ℝ) {R : ℝ}
    (h₂ : Integrable (fun x => (x - center) ^ 2)
      (normalizedGapMeasure (fun ω x => u ω x - v ω x) E ω))
    (hR : (∫ x, (x - center) ^ 2 ∂normalizedGapMeasure (fun ω x => u ω x - v ω x) E ω) / m ≤ R) :
    let g (x : ℝ) := (u ω (center + Real.sqrt m * x) - v ω (center + Real.sqrt m * x)) / Real.sqrt m
    Integrable (fun x => x ^ 2 * g x) ∧ (∫ x, x ^ 2 * g x) ≤ R * ∫ x, g x := by
  intro g
  let h := Real.sqrt m
  have hh : 0 < h := Real.sqrt_pos.mpr hm
  have hq : Integrable (fun x => (x - center) ^ 2 * (u ω x - v ω x)) :=
    integrable_mul_of_normalizedGapMeasure hω hg hgi (fun x => sub_nonneg.mpr (ho x)) hM h₂
  have he (x : ℝ) : x ^ 2 * g x =
      ((center + h * x - center) ^ 2 * (u ω (center + h * x) - v ω (center + h * x))) / (m * h) := by
    change _ = _
    dsimp only [g]
    rw [show Real.sqrt m = h from rfl, show center + h * x - center = h * x by ring, mul_pow,
      Real.sq_sqrt hm.le]
    field_simp [hm.ne', hh.ne']
  refine ⟨?_, ?_⟩
  · simp_rw [he]
    exact ((integrable_comp_mul_left_iff _ hh.ne').2 (hq.comp_add_left center)).div_const _
  · let U : ℝ × ℝ → ℝ := fun p => u ω p.2
    let V : ℝ × ℝ → ℝ := fun p => v ω p.2
    have hScale (φ : ℝ → ℝ) : (∫ x, φ x * g x) =
        (∫ x, φ ((x - center) / h) * (u ω x - v ω x)) / m := by
      simpa only [g, U, V, h, SelectionSourceBudget.rescaledField, ← sub_div] using
        frozen_parabolic_tested_gap hm 0 center 0 U V φ
    have hmass : (∫ x, g x) = (∫ x, u ω x - v ω x) / m := by
      simpa only [one_mul] using hScale (fun _ => (1 : ℝ))
    rw [hScale (fun x => x ^ 2), hmass]
    have hpoly (x : ℝ) : ((x - center) / h) ^ 2 * (u ω x - v ω x) =
        ((x - center) ^ 2 * (u ω x - v ω x)) / m := by
      rw [div_pow, Real.sq_sqrt hm.le]
      ring
    simp_rw [hpoly, integral_div]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hm.le
    have hn := integral_normalizedGapMeasure (g := fun ω x => u ω x - v ω x) hω hg hgi (fun x => sub_nonneg.mpr (ho x)) hM
      (fun x => (x - center) ^ 2)
    rw [hn, div_div, mul_comm (∫ x, u ω x - v ω x)] at hR
    rw [div_le_iff₀ (mul_pos hm hM)] at hR
    exact (div_le_iff₀ hm).mpr (hR.trans_eq (by ring))

end SBM
