import SBM.SelectionGapBracketLower

open MeasureTheory Set

namespace SBM

/-- For ordered nonnegative fields, the tested gap, generator and
Walsh bracket have bounds in terms of the same normalized total gap. -/
theorem critical_normalized_gap_rates
    {u v φ ψ : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v)
    (hum : Measurable u) (hvm : Measurable v) (hφ : Measurable φ) (hψ : Measurable ψ)
    (ho : ∀ x, 0 ≤ v x ∧ v x ≤ u x)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    {η z C : ℝ} (hη : 0 ≤ η) (hz : 0 < z) (hC : 0 ≤ C)
    (hψB : ∀ x, |ψ x| ≤ C * Real.sqrt (φ x)) :
    let M := (∫ x, u x - v x) / z
    let p := (∫ x, φ x * (u x - v x)) / z
    let d := (∫ x, ψ x * (u x - v x)) / (2 * z)
    let α := (∫ x, φ x ^ 2 * (regularizedCoeff η (u x) - regularizedCoeff η (v x)) ^ 2) / z ^ 2
    0 ≤ p ∧ p ≤ M ∧ 0 ≤ α ∧ α ≤ M / z ∧ |d| ≤ (C / 2) * Real.sqrt (p * M) := by
  intro M p d α
  let g (x : ℝ) := u x - v x
  let β (x : ℝ) := φ x ^ 2 * (regularizedCoeff η (u x) - regularizedCoeff η (v x)) ^ 2
  have hgI : Integrable g := hu.sub hv
  have hg₀ (x : ℝ) : 0 ≤ g x := sub_nonneg.mpr (ho x).2
  have hpI : Integrable (fun x => φ x * g x) :=
    hgI.bdd_mul hφ.aestronglyMeasurable ⟨1, fun x => by rw [Real.norm_of_nonneg (hφ₀ x)]; exact hφ₁ x⟩
  have hp₀ : 0 ≤ ∫ x, φ x * g x := integral_nonneg (fun x => mul_nonneg (hφ₀ x) (hg₀ x))
  have hpB : (∫ x, φ x * g x) ≤ ∫ x, g x :=
    integral_mono hpI hgI (fun x => mul_le_of_le_one_left (hg₀ x) (hφ₁ x))
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have hβ₀ (x : ℝ) : 0 ≤ β x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hβg (x : ℝ) : β x ≤ g x := by
    have hd := regularizedCoeff_sq_sub_le hη ((ho x).1.trans (ho x).2) (ho x).1
    have hi : φ x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (hφ₀ x) (sub_nonneg.mpr (hφ₁ x))]
    refine (mul_le_of_le_one_left (sq_nonneg _) hi).trans ?_
    change |g x| ≥ _ at hd
    simpa only [abs_of_nonneg (hg₀ x)] using hd
  have hβm : Measurable β :=
    (hφ.pow_const 2).mul (((hσ.comp hum).sub (hσ.comp hvm)).pow_const 2)
  have hβI : Integrable β := hgI.mono' hβm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hβ₀ x)).trans_le (hβg x))
  have hα : α ≤ M / z := by
    change (∫ x, β x) / z ^ 2 ≤ ((∫ x, g x) / z) / z
    rw [div_div, ← pow_two]
    exact div_le_div_of_nonneg_right (integral_mono hβI hgI hβg) (sq_nonneg _)
  refine ⟨div_nonneg hp₀ hz.le, div_le_div_of_nonneg_right hpB hz.le,
    div_nonneg (integral_nonneg hβ₀) (sq_nonneg _), hα, ?_⟩
  have hgen := tested_gap_generator_abs_le hgI hφ hψ hC hg₀ hφ₀ hφ₁ hψB
  have hS : Real.sqrt (p * M) = Real.sqrt ((∫ x, φ x * g x) * (∫ x, g x)) / z := by
    change Real.sqrt (((∫ x, φ x * g x) / z) * ((∫ x, g x) / z)) = _
    rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg hp₀ (integral_nonneg hg₀)),
      Real.sqrt_mul_self hz.le]
  rw [hS]
  change |(∫ x, ψ x * g x) / (2 * z)| ≤ _
  rw [abs_div, abs_of_pos (mul_pos two_pos hz)]
  exact (div_le_div_of_nonneg_right hgen (by positivity)).trans_eq (by field_simp)

end SBM
