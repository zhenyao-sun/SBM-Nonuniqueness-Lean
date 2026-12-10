import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SBM

/-- The deterministic initial density used in the archived construction. -/
def tent (x : ℝ) : ℝ := max (1 - |x|) 0

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _

theorem continuous_tent : Continuous tent :=
  (continuous_const.sub continuous_abs).max continuous_const

theorem tent_at_zero : tent 0 = 1 := by norm_num [tent]

theorem tent_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : tent x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)

theorem tent_hasCompactSupport : HasCompactSupport tent := by
  apply HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc
  intro x hx
  apply tent_eq_zero_of_one_le_abs
  by_contra h
  exact hx (abs_lt.mp (lt_of_not_ge h) |> fun h' => ⟨h'.1.le, h'.2.le⟩)

/-- The noise coefficient in the nonnegative regularized equations. -/
noncomputable def regularizedCoeff (η z : ℝ) : ℝ :=
  Real.sqrt (max z 0 + η) - Real.sqrt η

theorem regularizedCoeff_nonneg (η z : ℝ) : 0 ≤ regularizedCoeff η z := by
  apply sub_nonneg.mpr
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (le_max_right z 0))

theorem regularizedCoeff_sq {η z : ℝ} (hη : 0 ≤ η) (hz : 0 ≤ z) :
    regularizedCoeff η z ^ 2 = z - 2 * Real.sqrt η * regularizedCoeff η z := by
  simp only [regularizedCoeff, max_eq_left hz]
  nlinarith [Real.sq_sqrt hη, Real.sq_sqrt (add_nonneg hz hη)]

theorem regularizedCoeff_sq_le {η z : ℝ} (hη : 0 ≤ η) (hz : 0 ≤ z) :
    regularizedCoeff η z ^ 2 ≤ z := by
  rw [regularizedCoeff_sq hη hz]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (regularizedCoeff_nonneg _ _))

theorem regularizedCoeff_sq_sub_le {η z w : ℝ}
    (hη : 0 ≤ η) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    (regularizedCoeff η z - regularizedCoeff η w) ^ 2 ≤ |z - w| := by
  have ordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      (regularizedCoeff η y - regularizedCoeff η x) ^ 2 ≤ y - x := by
    simp only [regularizedCoeff, max_eq_left hx, max_eq_left (hx.trans hxy)]
    have hs := Real.sqrt_le_sqrt (add_le_add_right hxy η)
    have hp := mul_nonneg (Real.sqrt_nonneg (x + η)) (sub_nonneg.mpr hs)
    nlinarith [Real.sq_sqrt (add_nonneg hx hη), Real.sq_sqrt (add_nonneg (hx.trans hxy) hη)]
  rcases le_total w z with h | h
  · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using ordered hw h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    nlinarith [ordered hz h]

/-- The ordered-difference inequality used for the mixed bracket. -/
theorem regularizedCoeff_mixed_le {η x y : ℝ}
    (hη : 0 ≤ η) (hy : 0 ≤ y) (hyx : y ≤ x) :
    regularizedCoeff η y * (regularizedCoeff η x - regularizedCoeff η y) ≤ (x - y) / 2 := by
  simp only [regularizedCoeff, max_eq_left hy, max_eq_left (hy.trans hyx)]
  have hs := Real.sqrt_le_sqrt (add_le_add_right hyx η)
  have hp := mul_nonneg (Real.sqrt_nonneg η)
    (sub_nonneg.mpr hs)
  nlinarith [Real.sq_sqrt (add_nonneg hy hη),
    Real.sq_sqrt (add_nonneg (hy.trans hyx) hη),
    sq_nonneg (Real.sqrt (x + η) - Real.sqrt (y + η))]

/-- Uniform approximation of the square root on the nonnegative half-line. -/
theorem sqrt_sub_regularizedCoeff_bounds {η z : ℝ} (hη : 0 ≤ η) (hz : 0 ≤ z) :
    0 ≤ Real.sqrt z - regularizedCoeff η z ∧
      Real.sqrt z - regularizedCoeff η z ≤ Real.sqrt η := by
  simp only [regularizedCoeff, max_eq_left hz]
  constructor
  · have h : Real.sqrt (z + η) ≤ Real.sqrt z + Real.sqrt η := by
      rw [Real.sqrt_le_iff]
      refine ⟨add_nonneg (Real.sqrt_nonneg z) (Real.sqrt_nonneg η), ?_⟩
      nlinarith [Real.sq_sqrt hz, Real.sq_sqrt hη,
        mul_nonneg (Real.sqrt_nonneg z) (Real.sqrt_nonneg η)]
    linarith
  · have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right hη : z ≤ z + η)
    linarith

/-- At each positive regularization scale the noise coefficient is globally
Lipschitz, including at and below zero. -/
theorem abs_regularizedCoeff_sub_le {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    |regularizedCoeff η x - regularizedCoeff η y| ≤
      |x - y| / (2 * Real.sqrt η) := by
  have ordered {a b : ℝ} (hab : b ≤ a) :
      regularizedCoeff η a - regularizedCoeff η b ≤ (a - b) / (2 * Real.sqrt η) := by
    let A := max a 0 + η
    let B := max b 0 + η
    have hAB : B ≤ A := add_le_add_right (max_le_max_right 0 hab) η
    have hηA : η ≤ A := le_add_of_nonneg_left (le_max_right _ _)
    have hηB : η ≤ B := le_add_of_nonneg_left (le_max_right _ _)
    have hdiff := Real.sqrt_le_sqrt hAB
    have hdenom : 0 < 2 * Real.sqrt η := mul_pos (by norm_num) (Real.sqrt_pos.2 hη)
    have hprod := mul_le_mul_of_nonneg_left
      (show 2 * Real.sqrt η ≤ Real.sqrt A + Real.sqrt B by
        linarith [Real.sqrt_le_sqrt hηA, Real.sqrt_le_sqrt hηB])
      (sub_nonneg.mpr hdiff)
    have hmax := abs_max_sub_max_le_abs a b (0 : ℝ)
    rw [abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (max_le_max_right 0 hab))] at hmax
    rw [le_div_iff₀ hdenom]
    change (Real.sqrt A - Real.sqrt η - (Real.sqrt B - Real.sqrt η)) *
      (2 * Real.sqrt η) ≤ a - b
    have hsqA := Real.sq_sqrt (hη.le.trans hηA)
    have hsqB := Real.sq_sqrt (hη.le.trans hηB)
    dsimp only [A, B] at hsqA hsqB
    nlinarith
  have hmono : Monotone (regularizedCoeff η) :=
    fun _ _ h => sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add_right (max_le_max_right 0 h) η)) _
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered h
  · rw [abs_sub_comm (regularizedCoeff η x), abs_sub_comm x]
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered h

end SBM
