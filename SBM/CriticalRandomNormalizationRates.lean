import SBM.CriticalNormalizedGapRates

open MeasureTheory

namespace SBM

/-- A nonnegative initial multiplier gives the same normalized gap
bounds. The drift time factor cancels the scaled spatial derivative. -/
theorem critical_weighted_normalization_rates
    {u v φ ψ : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v)
    (hum : Measurable u) (hvm : Measurable v) (hφ : Measurable φ) (hψ : Measurable ψ)
    (ho : ∀ x, 0 ≤ v x ∧ v x ≤ u x)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    {η w m C : ℝ} (hη : 0 ≤ η) (hw : 0 ≤ w) (hm : 0 < m) (hC : 0 ≤ C)
    (hψB : ∀ x, |ψ x| ≤ (C / m) * Real.sqrt (φ x)) :
    let M := w * ∫ x, u x - v x
    let p := w * ∫ x, φ x * (u x - v x)
    let d := m * (w * ((1 / 2 : ℝ) * ∫ x, ψ x * (u x - v x)))
    let α := m * (w ^ 2 * ∫ x, φ x ^ 2 * (regularizedCoeff η (u x) - regularizedCoeff η (v x)) ^ 2)
    0 ≤ p ∧ p ≤ M ∧ 0 ≤ α ∧ α ≤ (m * w) * M ∧ |d| ≤ (C / 2) * Real.sqrt (p * M) := by
  intro M p d α
  rcases eq_or_lt_of_le hw with hz | hw'
  · simp [M, p, d, α, ← hz]
  have h := critical_normalized_gap_rates hu hv hum hvm hφ hψ ho hφ₀ hφ₁ hη (inv_pos.mpr hw')
    (div_nonneg hC hm.le) hψB
  simp only [div_inv_eq_mul, inv_pow, mul_comm _ w, mul_comm _ (w ^ 2)] at h
  dsimp only [M, p, d, α]
  refine ⟨h.1, h.2.1, mul_nonneg hm.le h.2.2.1, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left h.2.2.2.1 hm.le).trans_eq (by ring)
  · rw [abs_mul, abs_of_nonneg hm.le]
    have hd := mul_le_mul_of_nonneg_left h.2.2.2.2 hm.le
    convert hd using 1 <;> field_simp

end SBM
