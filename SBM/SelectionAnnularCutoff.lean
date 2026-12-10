import SBM.SelectionAnnularHeat
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Set
open scoped ContDiff

namespace SBM.SelectionAnnularHeat

/-- A smooth cutoff equal to one on the two annular intervals and
supported a positive distance away from the origin. -/
theorem exists_annular_cutoff {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ Integrable φ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, r ≤ |x| → |x| ≤ 2 * r → φ x = 1) ∧
      ∀ x, φ x ≠ 0 → 3 * r / 4 ≤ |x| ∧ |x| ≤ 3 * r := by
  let p : ContDiffBump (3 * r / 2) := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  let n : ContDiffBump (-(3 * r / 2)) := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  let φ (x : ℝ) := p x + n x
  have hp (x : ℝ) (hx : x ≤ 0) : p x = 0 := p.zero_of_le_dist (by
    change 3 * r / 4 ≤ dist x (3 * r / 2)
    rw [Real.dist_eq, abs_of_nonpos (by linarith : x - 3 * r / 2 ≤ 0)]
    linarith)
  have hn (x : ℝ) (hx : 0 ≤ x) : n x = 0 := n.zero_of_le_dist (by
    change 3 * r / 4 ≤ dist x (-(3 * r / 2))
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ x - -(3 * r / 2))]
    linarith)
  have hφ : ContDiff ℝ ∞ φ := p.contDiff.add n.contDiff
  have hφs : HasCompactSupport φ := p.hasCompactSupport.add n.hasCompactSupport
  refine ⟨φ, hφ, hφs, hφ.continuous.integrable_of_hasCompactSupport hφs, ?_, ?_, ?_⟩
  · intro x
    refine ⟨add_nonneg (p.nonneg' _) (n.nonneg' _), ?_⟩
    rcases le_total x 0 with hx | hx
    · simpa [φ, hp x hx] using (n.le_one : n x ≤ 1)
    · simpa [φ, hn x hx] using (p.le_one : p x ≤ 1)
  · intro x h₁ h₂
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx] at h₁ h₂
      have he : n x = 1 := n.one_of_mem_closedBall (by
        change dist x (-(3 * r / 2)) ≤ r / 2
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith)
      simp [φ, hp x hx, he]
    · rw [abs_of_nonneg hx] at h₁ h₂
      have he : p x = 1 := p.one_of_mem_closedBall (by
        change dist x (3 * r / 2) ≤ r / 2
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith)
      simp [φ, hn x hx, he]
  · intro x hx
    rcases le_total x 0 with h | h
    · have he : dist x (-(3 * r / 2)) < 3 * r / 4 := by
        apply lt_of_not_ge
        intro hn'
        exact hx (by simp [φ, hp x h, n.zero_of_le_dist hn'])
      rw [Real.dist_eq, abs_lt] at he
      rw [abs_of_nonpos h]
      exact ⟨by linarith [he.2], by linarith [he.1]⟩
    · have he : dist x (3 * r / 2) < 3 * r / 4 := by
        apply lt_of_not_ge
        intro hp'
        exact hx (by simp [φ, hn x h, p.zero_of_le_dist hp'])
      rw [Real.dist_eq, abs_lt] at he
      rw [abs_of_nonneg h]
      exact ⟨by linarith [he.1], by linarith [he.2]⟩

end SBM.SelectionAnnularHeat
