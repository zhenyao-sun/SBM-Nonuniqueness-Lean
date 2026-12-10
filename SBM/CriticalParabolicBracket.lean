import SBM.CriticalPhysicalAbsorption
import SBM.FrozenParabolicTest
import SBM.SelectionGapBracketLower

open MeasureTheory Set

namespace SBM

/-- Dilation preserves compact support and supplies the physical
curvature constant and the integrability needed by the bracket identity. -/
theorem critical_parabolic_test
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {m C : ℝ} (hm : 0 < m) (center : ℝ)
    (hCurv : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x))
    (hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) :
    let ψ (x : ℝ) := φ ((x - center) / Real.sqrt m)
    ContDiff ℝ 2 ψ ∧ Integrable ψ ∧ Integrable (fun x => ψ x ^ 2) ∧
      Integrable (deriv (deriv ψ)) ∧ (∃ D : ℝ, ∀ x, |deriv ψ x| ≤ D) ∧
      (∀ x, |deriv (deriv ψ) x| ≤ (C / m) * Real.sqrt (ψ x)) ∧
      ∀ x ∉ Icc (center - Real.sqrt m) (center + Real.sqrt m), ψ x = 0 := by
  intro ψ
  have hψ : ContDiff ℝ 2 ψ := hφ.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψs (x : ℝ) (hx : x ∉ Icc (center - Real.sqrt m) (center + Real.sqrt m)) :
      ψ x = 0 := by
    apply hsupp
    intro hy
    refine hx ⟨?_, ?_⟩
    · have he := (le_div_iff₀ (Real.sqrt_pos.mpr hm)).mp hy.1
      linarith
    · have he := (div_le_iff₀ (Real.sqrt_pos.mpr hm)).mp hy.2
      linarith
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro' isCompact_Icc isClosed_Icc hψs
  have hψ₂ : HasCompactSupport (fun x => ψ x ^ 2) :=
    HasCompactSupport.intro' isCompact_Icc isClosed_Icc (fun x hx => by rw [hψs x hx, zero_pow (by decide)])
  have hψ' : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ).2.2
  have hψ'' : Continuous (deriv (deriv ψ)) := (contDiff_one_iff_deriv.mp hψ').2
  obtain ⟨D, hD⟩ := hψ'.continuous.abs.bddAbove_range_of_hasCompactSupport hψc.deriv.abs
  refine ⟨hψ, hψ.continuous.integrable_of_hasCompactSupport hψc,
    (hψ.continuous.pow 2).integrable_of_hasCompactSupport hψ₂,
    hψ''.integrable_of_hasCompactSupport hψc.deriv.deriv,
    ⟨D, fun x => hD (mem_range_self x)⟩, ?_, hψs⟩
  intro x
  rw [show ψ = (fun y => φ ((y - center) / Real.sqrt m)) from rfl,
    deriv_deriv_centered_parabolic_test hφ hm center, abs_div, abs_of_pos hm]
  have he := div_le_div_of_nonneg_right (hCurv ((x - center) / Real.sqrt m)) hm.le
  simpa only [mul_div_right_comm] using he

/-- The physical bracket and tested gap have exactly the unit-clock
normalization factors, including the length contribution (8eta/sqrt m). -/
theorem critical_parabolic_bracket_bound
    {u v ψ : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) (hψ : Measurable ψ)
    (hui : Integrable u) (hvi : Integrable v) (hv₀ : ∀ x, 0 ≤ v x) (hvu : ∀ x, v x ≤ u x)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∀ x, ψ x ≤ 1)
    {m η w z center : ℝ} (hm : 0 < m) (hη : 0 ≤ η) (hw : 0 ≤ w)
    (hsupp : ∀ x ∉ Icc (center - Real.sqrt m) (center + Real.sqrt m), ψ x = 0)
    (hz : (∫ x, u x - v x) / m ≤ z * (w * ∫ x, u x - v x)) :
    let y := (∫ x in Icc (center - Real.sqrt m) (center + Real.sqrt m), v x) / m
    let p := w * ∫ x, ψ x * (u x - v x)
    let A := w * ∫ x, u x - v x
    let α := m * (w ^ 2 * ∫ x, ψ x ^ 2 * (regularizedCoeff η (u x) - regularizedCoeff η (v x)) ^ 2)
    (0 ≤ p ∧ p ≤ A ∧ 0 ≤ y) ∧
      (0 ≤ α ∧ p ^ 2 ≤ α * (4 * y + 2 * z * A + 8 * (η / Real.sqrt m))) := by
  intro y p A α
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hlr : center - Real.sqrt m ≤ center + Real.sqrt m := by linarith
  have hg (x : ℝ) : 0 ≤ u x - v x := sub_nonneg.mpr (hvu x)
  have hψi := (hui.sub hvi).bdd_mul hψ.aestronglyMeasurable
    ⟨1, fun x => (Real.norm_of_nonneg (hψ₀ x)).trans_le (hψ₁ x)⟩
  have hTest := tested_gap_sq_le_bracket_on_interval hu hv hψ hui hvi hv₀ hvu
    hψ₀ hψ₁ hlr hsupp hη
  have hα : 0 ≤ α := mul_nonneg hm.le
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine ⟨⟨mul_nonneg hw (integral_nonneg fun x => mul_nonneg (hψ₀ x) (hg x)),
    mul_le_mul_of_nonneg_left (integral_mono hψi (hui.sub hvi)
      (fun x => mul_le_of_le_one_left (hg x) (hψ₁ x))) hw,
    div_nonneg (integral_nonneg hv₀) hm.le⟩, hα, ?_⟩
  let g := ∫ x, u x - v x
  let a := ∫ x, ψ x ^ 2 * (regularizedCoeff η (u x) - regularizedCoeff η (v x)) ^ 2
  calc
    p ^ 2 ≤ w ^ 2 * (a * (4 * (∫ x in Icc (center - Real.sqrt m) (center + Real.sqrt m), v x) +
        2 * g + 4 * η * ((center + Real.sqrt m) - (center - Real.sqrt m)))) := by
      simpa only [p, mul_pow] using mul_le_mul_of_nonneg_left hTest (sq_nonneg w)
    _ = α * (4 * y + 2 * (g / m) + 8 * (η / Real.sqrt m)) := by
      let M := ∫ x in Icc (center - Real.sqrt m) (center + Real.sqrt m), v x
      have hq : m * (η / Real.sqrt m) = η * Real.sqrt m := by
        calc
          m * (η / Real.sqrt m) = (Real.sqrt m * Real.sqrt m) * (η / Real.sqrt m) := by
            rw [Real.mul_self_sqrt hm.le]
          _ = η * Real.sqrt m := by field_simp
      have hdiv (b : ℝ) : m * (b / m) = b := by rw [mul_comm, div_mul_cancel₀ _ hm.ne']
      have hMass : m * (4 * (M / m) + 2 * (g / m) + 8 * (η / Real.sqrt m)) =
          4 * M + 2 * g + 4 * η * ((center + Real.sqrt m) - (center - Real.sqrt m)) := by
        rw [mul_add, mul_add, mul_left_comm m 4, mul_left_comm m 2, mul_left_comm m 8, hdiv, hdiv, hq]
        ring
      change w ^ 2 * (a * (4 * M + 2 * g + _)) =
        m * (w ^ 2 * a) * (4 * (M / m) + 2 * (g / m) + 8 * (η / Real.sqrt m))
      rw [mul_comm m (w ^ 2 * a), mul_assoc (w ^ 2 * a), hMass]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hz]) hα

end SBM
