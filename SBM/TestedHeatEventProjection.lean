import SBM.TestedFieldEventFubini
import SBM.Statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Projection of a space-time field test to a fixed event commutes
with both deterministic integrations. -/
theorem setIntegral_testedField_time_comm
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφI : Integrable φ) {M t : ℝ} (ht : 0 ≤ t)
    (hi : ∀ r x, Integrable (fun ω => u ω r x) P)
    (hb : ∀ r x, (∫ ω, |u ω r x| ∂P) ≤ M) (A : Set Ω) :
    Integrable (fun ω => ∫ r in 0..t, ∫ x, φ x * u ω r x) P ∧
      (∫ ω in A, (∫ r in 0..t, ∫ x, φ x * u ω r x) ∂P) =
        ∫ r in 0..t, ∫ x, φ x * (∫ ω in A, u ω r x ∂P) := by
  let U (r : ℝ) (z : Ω × ℝ) := u z.1 r z.2
  have hU (r : ℝ) : Measurable (U r) :=
    hu.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let S (z : Ω × ℝ) := ∫ x, φ x * u z.1 z.2 x
  have hS : Measurable S := by
    have hm : Measurable (fun z : (Ω × ℝ) × ℝ => φ z.2 * u z.1.1 z.1.2 z.2) :=
      (hφ.comp measurable_snd).mul
        (hu.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hB (r : ℝ) := integral_abs_weighted_field_le (U r) (hU r) φ hφ hφI (hi r) (hb r)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 t)
  letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hConst : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const _
  have hI := integrable_weighted_field (ν := ν) S hS (fun _ => 1)
    measurable_const hConst (fun r => (hB r).1) (fun r => (hB r).2) univ
  rw [Measure.restrict_univ] at hI
  have h := setIntegral_weighted_field_comm (ν := ν) S hS (fun _ => 1)
    measurable_const hConst (fun r => (hB r).1) (fun r => (hB r).2) A
  simp only [one_mul, S, ν] at h
  simp_rw [intervalIntegral.integral_of_le ht]
  refine ⟨?_, ?_⟩
  · simpa only [S, ν, one_mul, intervalIntegral.integral_of_le ht] using hI.integral_prod_left
  · rw [h]
    exact integral_congr_ae (ae_of_all _ fun r =>
      setIntegral_weighted_field_comm (U r) (hU r) φ hφ hφI (hi r) (hb r) A)

end SBM
