import SBM.WhiteNoise
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Union

open MeasureTheory Set

namespace SBM

/-- A finite nonempty set of times has a monotone enumeration, held
constant after its last entry. -/
theorem exists_endpoint_clock (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ N : ℕ, ∃ clock : ℕ → ℝ, Monotone clock ∧
      (∀ i, clock i ∈ S) ∧ (∀ x ∈ S, ∃ i ≤ N, clock i = x) := by
  let N := S.card - 1
  have hN : N < S.card := Nat.sub_lt (Finset.card_pos.mpr hS) Nat.one_pos
  let e := S.orderEmbOfFin rfl
  let clock (i : ℕ) := e ⟨min i N, (min_le_right _ _).trans_lt hN⟩
  refine ⟨N, clock, ?_, fun i => S.orderEmbOfFin_mem rfl _, ?_⟩
  · intro i j hij
    exact e.monotone (min_le_min_right N hij)
  · intro x hx
    have hxe : x ∈ Set.range e := by
      change x ∈ Set.range (S.orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, hi⟩ := hxe
    have hiN : (i : ℕ) ≤ N := Nat.le_sub_one_of_lt i.isLt
    refine ⟨i, hiN, ?_⟩
    have he : (⟨min (i : ℕ) N, (min_le_right _ _).trans_lt hN⟩ : Fin S.card) = i :=
      Fin.ext (min_eq_left hiN)
    exact (congrArg e he).trans hi

/-- On a cell, membership in a rectangle's time interval is constant
whenever its endpoints occur on the same clock. -/
theorem mem_timeInterval_iff_cell {clock : ℕ → ℝ} (hc : Monotone clock)
    {i k l : ℕ} {t : ℝ} (ht : t ∈ Ioc (clock i) (clock (i + 1))) :
    t ∈ Ioc (clock k) (clock l) ↔ clock k ≤ clock i ∧ clock (i + 1) ≤ clock l := by
  constructor
  · intro h
    constructor
    · by_contra hh
      have hi : i + 1 ≤ k := Nat.succ_le_of_lt (lt_of_not_ge fun hk => hh (hc hk))
      exact (not_lt_of_ge (ht.2.trans (hc hi))) h.1
    · by_contra hh
      have hi : l ≤ i := Nat.lt_succ_iff.mp (lt_of_not_ge fun hk => hh (hc hk))
      exact (not_le_of_gt ht.1) (h.2.trans (hc hi))
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.trans_lt ht.1, ht.2.trans h₂⟩

/-- The spatial coefficient of a linear combination of rectangles on
one cell of a partition of their endpoints. -/
noncomputable def rectangleSliceWeight {n : ℕ} (R : Fin n → Rectangle) (a : Fin n → ℝ)
    (l r y : ℝ) : ℝ :=
  ∑ j, if (R j).start ≤ l ∧ r ≤ (R j).stop then
    (R j).spatial.indicator (fun _ => a j) y else 0

theorem measurable_rectangleSliceWeight {n : ℕ} (R : Fin n → Rectangle) (a : Fin n → ℝ)
    (l r : ℝ) : Measurable (rectangleSliceWeight R a l r) := by
  classical
  apply Finset.measurable_sum
  intro j _
  split_ifs
  · exact measurable_const.indicator (R j).measurable_spatial
  · exact measurable_const

theorem memLp_rectangleSliceWeight {n : ℕ} (R : Fin n → Rectangle) (a : Fin n → ℝ)
    (l r : ℝ) : MemLp (rectangleSliceWeight R a l r) 2 volume := by
  classical
  apply memLp_finset_sum
  intro j _
  split_ifs
  · exact memLp_indicator_const 2 (R j).measurable_spatial _ (Or.inr (R j).finite_spatial.ne)
  · exact MemLp.zero

/-- A linear combination of rectangle indicators decomposes exactly
into the half-open cells of any partition containing its endpoints. -/
theorem rectangle_sum_eq_timeSlices {n N : ℕ} (R : Fin n → Rectangle) (a : Fin n → ℝ)
    {clock : ℕ → ℝ} (hc : Monotone clock)
    (hs : ∀ j, ∃ i ≤ N, clock i = (R j).start)
    (he : ∀ j, ∃ i ≤ N, clock i = (R j).stop) (z : SpaceTime) :
    (∑ j, (R j).region.indicator (fun _ => a j) z) =
      ∑ i ∈ Finset.range N, (Ioc (clock i) (clock (i + 1))).indicator
        (fun _ => rectangleSliceWeight R a (clock i) (clock (i + 1)) z.2) z.1 := by
  classical
  by_cases hz : z.1 ∈ Ioc (clock 0) (clock N)
  · obtain ⟨i, hi, hzᵢ⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc N clock hz)
    have huniq (j : ℕ) (hj : j ≠ i) : z.1 ∉ Ioc (clock j) (clock (j + 1)) := by
      rcases lt_or_gt_of_ne hj with hj | hj
      · exact fun h => (not_lt_of_ge (h.2.trans (hc (Nat.succ_le_of_lt hj)))) hzᵢ.1
      · exact fun h => (not_lt_of_ge (hzᵢ.2.trans (hc (Nat.succ_le_of_lt hj)))) h.1
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => indicator_of_notMem (huniq j hji) _),
      indicator_of_mem hzᵢ]
    unfold rectangleSliceWeight
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨k, _, hk⟩ := hs j
    obtain ⟨l, _, hl⟩ := he j
    have htime := mem_timeInterval_iff_cell hc (k := k) (l := l) hzᵢ
    rw [hk, hl] at htime
    by_cases h : (R j).start ≤ clock i ∧ clock (i + 1) ≤ (R j).stop
    · have h' := htime.mpr h
      simp [h, Rectangle.region, Set.indicator, h', mem_prod]
    · have h' := mt htime.mp h
      simp [h, Rectangle.region, Set.indicator, h', mem_prod]
  · have hzero : ∀ j, z ∉ (R j).region := by
      intro j hj
      obtain ⟨k, _, hk⟩ := hs j
      obtain ⟨l, hlN, hl⟩ := he j
      exact hz ⟨(hc (Nat.zero_le k)).trans_lt (hk ▸ hj.1.1), (hl ▸ hj.1.2).trans (hc hlN)⟩
    have hzero' : ∀ i ∈ Finset.range N, z.1 ∉ Ioc (clock i) (clock (i + 1)) := by
      intro i hi h
      exact hz ⟨(hc (Nat.zero_le i)).trans_lt h.1,
        h.2.trans (hc (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))⟩
    simp only [indicator_of_notMem (hzero _), Finset.sum_const_zero]
    symm
    exact Finset.sum_eq_zero fun i hi => indicator_of_notMem (hzero' i hi) _

end SBM
