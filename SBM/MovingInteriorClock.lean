import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter

namespace SBM.SelectionInteriorCutoff

/-- A globally bounded positive clock that is the exact shifted time,
with unit derivative, throughout the response interval. -/
theorem exists_bounded_moving_clock {m a T : ℝ} (hm : 0 < m) (haT : a ≤ T) :
    ∃ (h d : ℝ → ℝ),
      Continuous d ∧ (∀ t, HasDerivAt h (d t) t) ∧
      (∀ t, m / 2 ≤ h t ∧ h t ≤ m + (T - a) + m / 4) ∧
      (∀ t, 0 ≤ d t ∧ d t ≤ 1) ∧
      ∀ t ∈ Icc a T, h t = m + (t - a) ∧ d t = 1 := by
  let c := (a + T) / 2
  let b : ContDiffBump c := ⟨(T - a) / 2 + m / 8, (T - a) / 2 + m / 4,
    by linarith, by linarith⟩
  let d : ℝ → ℝ := b
  let h (t : ℝ) := m + ∫ r in a..t, d r
  have hd : Continuous d := b.continuous
  have hBounds (t : ℝ) : 0 ≤ d t ∧ d t ≤ 1 := ⟨b.nonneg' t, b.le_one⟩
  have hOne (t : ℝ) (ht : t ∈ Icc a T) : d t = 1 := b.one_of_mem_closedBall (by
    change dist t c ≤ (T - a) / 2 + m / 8
    rw [Real.dist_eq, abs_le]
    dsimp [c]
    constructor <;> linarith [ht.1, ht.2])
  have hZero (t : ℝ) (ht : t ≤ a - m / 4 ∨ T + m / 4 ≤ t) : d t = 0 :=
    b.zero_of_le_dist (by
      change (T - a) / 2 + m / 4 ≤ dist t c
      rw [Real.dist_eq, le_abs]
      dsimp [c]
      rcases ht with ht | ht
      · right; linarith
      · left; linarith)
  have hInt (s t : ℝ) : IntervalIntegrable d volume s t := hd.intervalIntegrable s t
  have hMass (s t : ℝ) (hst : s ≤ t) : 0 ≤ (∫ r in s..t, d r) ∧ (∫ r in s..t, d r) ≤ t - s := by
    refine ⟨intervalIntegral.integral_nonneg hst (fun r _ => (hBounds r).1), ?_⟩
    have he := intervalIntegral.integral_mono_on hst (hInt s t) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun r _ => (hBounds r).2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using he
  have hMon : Monotone h := by
    intro s t hst
    have he := intervalIntegral.integral_add_adjacent_intervals (hInt a s) (hInt s t)
    have hn := (hMass s t hst).1
    dsimp [h]
    linarith
  have hFlat (s t : ℝ) (hst : s ≤ t) (hZ : ∀ r ∈ Icc s t, d r = 0) :
      (∫ r in s..t, d r) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    rwa [uIcc_of_le hst]
  have hLeft : m / 2 ≤ h (a - m / 4) := by
    dsimp [h]
    rw [intervalIntegral.integral_symm]
    have hb := (hMass (a - m / 4) a (by linarith)).2
    linarith
  have hRight : h (T + m / 4) ≤ m + (T - a) + m / 4 := by
    dsimp [h]
    linarith [(hMass a (T + m / 4) (by linarith)).2]
  refine ⟨h, d, hd, fun t => (intervalIntegral.integral_hasDerivAt_right (hInt a t)
    hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt).const_add _, ?_, hBounds, ?_⟩
  · intro t
    constructor
    · rcases le_total (a - m / 4) t with ht | ht
      · exact hLeft.trans (hMon ht)
      · have he := intervalIntegral.integral_add_adjacent_intervals (hInt a t) (hInt t (a - m / 4))
        rw [hFlat t _ ht (fun r hr => hZero r (Or.inl hr.2)), add_zero] at he
        rwa [show h t = h (a - m / 4) from congrArg (m + ·) he]
    · rcases le_total t (T + m / 4) with ht | ht
      · exact (hMon ht).trans hRight
      · have he := intervalIntegral.integral_add_adjacent_intervals (hInt a (T + m / 4)) (hInt (T + m / 4) t)
        rw [hFlat _ t ht (fun r hr => hZero r (Or.inr hr.1)), add_zero] at he
        rwa [show h t = h (T + m / 4) from congrArg (m + ·) he.symm]
  · intro t ht
    refine ⟨?_, hOne t ht⟩
    have he : (∫ r in a..t, d r) = ∫ r in a..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun r hr => hOne r ⟨hr.1, hr.2.trans ht.2⟩
    simp [h, he]

end SBM.SelectionInteriorCutoff
