import SBM.SelectionBrownianSource

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open SBM.SelectionSourceBudget

namespace SBM

/-- A compactly supported Lipschitz bump has a quantitative spatial
L² translation bound, uniform in the center. -/
theorem integral_sq_sourceBump_sub_le {m R x x' : ℝ} (hm : 0 < m) (hR : 0 ≤ R)
    {w : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L w)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hxx : |x' - x| ≤ 1) :
    (∫ y, (sourceBump m x' w y - sourceBump m x w y) ^ 2) ≤
      (2 * (1 + Real.sqrt m * R)) *
        ((m ^ (-(1 / 4 : ℝ)) * L / Real.sqrt m) * |x' - x|) ^ 2 := by
  let a := Real.sqrt m
  let A := 1 + a * R
  let C := m ^ (-(1 / 4 : ℝ)) * (L : ℝ) / a
  let I := Icc (x - A) (x + A)
  have ha : 0 < a := Real.sqrt_pos.mpr hm
  have hA : 0 ≤ A := add_nonneg zero_le_one (mul_nonneg ha.le hR)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (Real.rpow_nonneg hm.le _) (by positivity)) ha.le
  have hLip (y : ℝ) : |sourceBump m x' w y - sourceBump m x w y| ≤ C * |x' - x| := by
    have h := hL.dist_le_mul ((y - x') / a) ((y - x) / a)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div,
      show y - x' - (y - x) = -(x' - x) by ring, abs_div, abs_neg, abs_of_pos ha] at h
    unfold sourceBump
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hm.le _)]
    exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le _)).trans_eq (by
      unfold C
      simp only [div_eq_mul_inv]
      ring)
  have hzero (y : ℝ) (hy : y ∉ I) :
      sourceBump m x' w y = 0 ∧ sourceBump m x w y = 0 := by
    have hfar : A < |y - x| := by
      apply lt_of_not_ge
      intro hh
      apply hy
      obtain ⟨h₁, h₂⟩ := abs_le.mp hh
      exact ⟨by linarith, by linarith⟩
    have hnear := abs_sub_le y x' x
    have hfar' : a * R < |y - x'| := by
      unfold A at hfar
      linarith
    have hfar₀ : a * R < |y - x| := by
      unfold A at hfar
      linarith
    have hp (z : ℝ) (hz : a * R < |y - z|) : R < |(y - z) / a| := by
      rw [abs_div, abs_of_pos ha, lt_div_iff₀ ha, mul_comm]
      exact hz
    exact ⟨by rw [sourceBump, hw₀ _ (hp _ hfar'), mul_zero],
      by rw [sourceBump, hw₀ _ (hp _ hfar₀), mul_zero]⟩
  have hb (z : ℝ) : MemLp (sourceBump m z w) 2 volume := by
    have hw : Measurable (sourceBump m z w) := by
      unfold sourceBump
      exact (hL.continuous.measurable.comp (by fun_prop)).const_mul _
    have hb₀ := (SelectionBrownianSource.integral_sourceBump_sq hm z w).trans hunit
    apply (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
    by_contra h
    rw [integral_undef h] at hb₀
    exact zero_ne_one hb₀
  let d (y : ℝ) := sourceBump m x' w y - sourceBump m x w y
  let K := (C * |x' - x|) ^ 2
  have hi : Integrable (fun y => d y ^ 2) := ((hb x').sub (hb x)).integrable_sq
  have hI : Integrable (I.indicator fun _ => K) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by
      dsimp [I]
      simp))
  have hle (y : ℝ) : d y ^ 2 ≤ I.indicator (fun _ => K) y := by
    by_cases hy : y ∈ I
    · rw [indicator_of_mem hy, ← sq_abs (d y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hLip y) 2
    · obtain ⟨h₁, h₂⟩ := hzero y hy
      simp [indicator_of_notMem hy, d, h₁, h₂]
  have h := integral_mono hi hI hle
  change (∫ y, d y ^ 2) ≤ 2 * A * K
  refine h.trans_eq ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def]
  change (volume (Icc (x - A) (x + A))).toReal • K = 2 * A * K
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]
  ring

end SBM
