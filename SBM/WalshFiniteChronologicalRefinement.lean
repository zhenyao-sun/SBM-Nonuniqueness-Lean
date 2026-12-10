import SBM.WalshTwelfthBoundedClipping
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Union

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SBM

variable {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

private noncomputable def endpointSet (R : ι → Rectangle) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.univ.image (fun i ↦ (R i).start)) ∪
    (Finset.univ.image (fun i ↦ (R i).stop)))

private theorem zero_mem_endpointSet (R : ι → Rectangle) : 0 ∈ endpointSet R := by
  classical
  simp [endpointSet]

private theorem start_mem_endpointSet (R : ι → Rectangle) (i : ι) :
    (R i).start ∈ endpointSet R := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem stop_mem_endpointSet (R : ι → Rectangle) (i : ι) :
    (R i).stop ∈ endpointSet R := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem endpointSet_nonneg (R : ι → Rectangle) {x : ℝ} (hx : x ∈ endpointSet R) :
    0 ≤ x := by
  classical
  simp only [endpointSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hx
  rcases hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact le_rfl
  · exact (R i).nonneg_start
  · exact (R i).nonneg_start.trans (R i).start_le_stop

private theorem endpointSet_nonempty (R : ι → Rectangle) : (endpointSet R).Nonempty :=
  ⟨0, zero_mem_endpointSet R⟩

private noncomputable def endpointClock (R : ι → Rectangle) (k : ℕ) : ℝ :=
  (endpointSet R).orderEmbOfFin rfl
    ⟨min k ((endpointSet R).card - 1),
      (min_le_right _ _).trans_lt (Nat.sub_lt (Finset.card_pos.mpr (endpointSet_nonempty R)) (by decide))⟩

private theorem endpointClock_mono (R : ι → Rectangle) : Monotone (endpointClock R) :=
  fun _ _ h ↦ ((endpointSet R).orderEmbOfFin rfl).monotone (min_le_min_right _ h)

private theorem endpointClock_zero (R : ι → Rectangle) : endpointClock R 0 = 0 := by
  have hpos := Finset.card_pos.mpr (endpointSet_nonempty R)
  unfold endpointClock
  simp only [zero_min]
  rw [Finset.orderEmbOfFin_zero rfl hpos]
  exact le_antisymm
    (Finset.min'_le _ _ (zero_mem_endpointSet R))
    (endpointSet_nonneg R (Finset.min'_mem _ _))

private theorem endpointClock_last (R : ι → Rectangle) :
    endpointClock R ((endpointSet R).card - 1) =
      (endpointSet R).max' (endpointSet_nonempty R) := by
  unfold endpointClock
  simp only [min_self]
  exact Finset.orderEmbOfFin_last rfl (Finset.card_pos.mpr (endpointSet_nonempty R))

private theorem endpoint_has_clock_index (R : ι → Rectangle) {x : ℝ}
    (hx : x ∈ endpointSet R) : ∃ j, endpointClock R j = x := by
  have h : x ∈ Set.range ((endpointSet R).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨j, hj⟩ := h
  use j.val
  unfold endpointClock
  simp only [min_eq_left (Nat.le_sub_one_of_lt j.isLt)]
  exact hj

private theorem start_le_clock_of_mem_row (R : ι → Rectangle) (i : ι) {j : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (endpointClock R j) (endpointClock R (j + 1)))
    (hi : (R i).start < t) : (R i).start ≤ endpointClock R j := by
  obtain ⟨k, hk⟩ := endpoint_has_clock_index R (start_mem_endpointSet R i)
  by_contra h
  have hjk : j < k := by
    apply lt_of_not_ge
    intro hkj
    exact h (hk ▸ endpointClock_mono R hkj)
  have hc := endpointClock_mono R (Nat.succ_le_of_lt hjk)
  exact (not_lt_of_ge (ht.2.trans (hk ▸ hc))) hi

private theorem clock_le_stop_of_mem_row (R : ι → Rectangle) (i : ι) {j : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (endpointClock R j) (endpointClock R (j + 1)))
    (hi : t ≤ (R i).stop) : endpointClock R (j + 1) ≤ (R i).stop := by
  obtain ⟨k, hk⟩ := endpoint_has_clock_index R (stop_mem_endpointSet R i)
  by_contra h
  have hkj : k < j + 1 := by
    apply lt_of_not_ge
    intro hjk
    exact h (hk ▸ endpointClock_mono R hjk)
  have hc := endpointClock_mono R (Nat.lt_succ_iff.mp hkj)
  exact (not_le_of_gt ht.1) (hi.trans (hk ▸ hc))

private noncomputable def spatialSignature (R : ι → Rectangle) (x : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ x ∈ (R i).spatial

private theorem mem_spatialSignature (R : ι → Rectangle) (x : ℝ) (i : ι) :
    i ∈ spatialSignature R x ↔ x ∈ (R i).spatial := by
  classical
  simp [spatialSignature]

private theorem measurableSet_spatialSignature_fiber (R : ι → Rectangle) (s : Finset ι) :
    MeasurableSet {x : ℝ | spatialSignature R x = s} := by
  classical
  have he : {x : ℝ | spatialSignature R x = s} =
      ⋂ i : ι, if i ∈ s then (R i).spatial else (R i).spatialᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro hx i
      have hh := mem_spatialSignature R x i
      rw [hx] at hh
      by_cases hi : i ∈ s <;> simp [hi, ← hh]
    · intro hx
      ext i
      rw [mem_spatialSignature]
      by_cases hi : i ∈ s
      · exact ⟨fun _ ↦ hi, fun _ ↦ by simpa only [hi, if_true] using hx i⟩
      · simp only [hi, iff_false]
        simpa only [hi, if_false, mem_compl_iff] using hx i
  rw [he]
  apply MeasurableSet.iInter
  intro i
  split_ifs
  · exact (R i).measurable_spatial
  · exact (R i).measurable_spatial.compl

private noncomputable def cellRectangle (R : ι → Rectangle)
    (B : Set ℝ) (hB : MeasurableSet B) (hBf : volume B < ∞)
    (j : ℕ) (s : Finset ι) : Rectangle where
  start := endpointClock R j
  stop := endpointClock R (j + 1)
  nonneg_start := endpointSet_nonneg R ((endpointSet R).orderEmbOfFin_mem rfl _)
  start_le_stop := endpointClock_mono R (Nat.le_succ _)
  spatial := B ∩ {x | spatialSignature R x = s}
  measurable_spatial := hB.inter (measurableSet_spatialSignature_fiber R s)
  finite_spatial := (measure_mono inter_subset_left).trans_lt hBf

private noncomputable def cellSimpleCoefficient (R : ι → Rectangle)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet[F.filtration (R i).start] (A i))
    (a : ι → ℝ) (j : ℕ) (s : Finset ι) : SimpleFunc Ω ℝ := by
  classical
  exact ∑ i ∈ s.filter (fun i ↦ (R i).start ≤ endpointClock R j ∧
      endpointClock R (j + 1) ≤ (R i).stop),
    SimpleFunc.piecewise (A i) (F.filtration.le _ _ (hA i)) (SimpleFunc.const Ω (a i)) 0

private theorem simpleFunc_sum_apply {J : Type*} (K : Finset J)
    (d : J → SimpleFunc Ω ℝ) (ω : Ω) : (∑ i ∈ K, d i) ω = ∑ i ∈ K, d i ω := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert i K hi ih => simp [Finset.sum_insert hi, SimpleFunc.coe_add, ih]

omit [IsProbabilityMeasure P] in
private theorem measurable_cellSimpleCoefficient (R : ι → Rectangle)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet[F.filtration (R i).start] (A i))
    (a : ι → ℝ) (j : ℕ) (s : Finset ι) :
    Measurable[F.filtration (endpointClock R j)] (cellSimpleCoefficient R A hA a j s) := by
  classical
  unfold cellSimpleCoefficient
  have hEv (i : ι) (hi : (R i).start ≤ endpointClock R j) :
      MeasurableSet[F.filtration (endpointClock R j)] (A i) :=
    F.filtration.mono hi _ (hA i)
  have h : Measurable[F.filtration (endpointClock R j)] (fun ω ↦
      ∑ i ∈ s.filter (fun i ↦ (R i).start ≤ endpointClock R j ∧
        endpointClock R (j + 1) ≤ (R i).stop), (A i).indicator (fun _ ↦ a i) ω) := by
    letI : MeasurableSpace Ω := F.filtration (endpointClock R j)
    exact Finset.measurable_sum _ (fun i hi ↦ measurable_const.indicator
      (hEv i (Finset.mem_filter.mp hi).2.1))
  convert h using 1
  funext ω
  simp only [simpleFunc_sum_apply, SimpleFunc.coe_piecewise, SimpleFunc.coe_const, SimpleFunc.coe_zero,
    Set.piecewise_eq_indicator]
  rfl

/-- Refine arbitrary finite elementary predictable rectangles to
chronological disjoint slabs, trim to a finite spatial window, and clip
the combined coefficient in each cell. All refined coefficients still
use only events known at the beginning of their slab. -/
theorem exists_twelfthChronologicalApproximation_of_elementary_clip
    (R : ι → Rectangle) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet[F.filtration (R i).start] (A i)) (a : ι → ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBf : volume B < ∞)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ U : TwelfthChronologicalApproximation F, ∀ ω z,
      U.toPredictableL2.val (ω, z) = B.indicator (fun _ ↦ walshAmplitudeClip b
        (∑ i, a i * ((A i) ×ˢ (R i).region).indicator (fun _ ↦ (1 : ℝ)) (ω, z))) z.2 := by
  classical
  let L := (endpointSet R).card - 1
  let e := Fintype.equivFin (Finset ι)
  let C (j : ℕ) (m : Fin (Fintype.card (Finset ι))) :=
    (cellSimpleCoefficient R A hA a j (e.symm m)).map (walshAmplitudeClip b)
  let Q (j : ℕ) (m : Fin (Fintype.card (Finset ι))) := cellRectangle R B hB hBf j (e.symm m)
  let U : TwelfthChronologicalApproximation F :=
    { cells := Fintype.card (Finset ι)
      slabs := L
      time := endpointClock R
      time_mono := endpointClock_mono R
      initial_nonneg := (endpointClock_zero R).ge
      rectangle := Q
      starts_after := fun _ _ ↦ le_rfl
      stops_before := fun _ _ ↦ le_rfl
      row_disjoint := by
        intro j i m him
        rw [Set.disjoint_left]
        rintro z ⟨_, _, hi⟩ ⟨_, _, hm⟩
        exact him (e.symm.injective (hi.symm.trans hm))
      coefficient := C
      coefficient_past := fun j m ↦ (continuous_walshAmplitudeClip b).measurable.comp
        (measurable_cellSimpleCoefficient R A hA a j (e.symm m)) }
  refine ⟨U, fun ω z ↦ ?_⟩
  unfold TwelfthChronologicalApproximation.toPredictableL2
  rw [PredictableL2.val_fromTwelfthSimpleSlabs]
  change (∑ i ∈ Finset.range L ×ˢ Finset.univ,
      (Q i.1 i.2).region.indicator (fun _ ↦ C i.1 i.2 ω) z) = _
  by_cases hz : z.2 ∈ B ∧ z.1 ∈ Ioc (endpointClock R 0) (endpointClock R L)
  · obtain ⟨j, hj, ht⟩ := by
      simpa only [mem_iUnion] using Ioc_subset_biUnion_Ioc L (endpointClock R) hz.2
    let m := e (spatialSignature R z.2)
    have hmem : (j, m) ∈ Finset.range L ×ˢ Finset.univ :=
      Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩
    have hm : z ∈ (Q j m).region := ⟨ht, hz.1, by simp [m]⟩
    rw [Finset.sum_eq_single_of_mem (j, m) hmem, indicator_of_mem hm, indicator_of_mem hz.1]
    · change walshAmplitudeClip b (cellSimpleCoefficient R A hA a j (e.symm m) ω) = _
      congr 1
      simp only [m, Equiv.symm_apply_apply, cellSimpleCoefficient, simpleFunc_sum_apply,
        spatialSignature, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Set.indicator, Set.mem_prod, Rectangle.region]
      have he : ((R i).start ≤ endpointClock R j ∧ endpointClock R (j + 1) ≤ (R i).stop) ↔
          z.1 ∈ Ioc (R i).start (R i).stop :=
        ⟨fun h ↦ ⟨h.1.trans_lt ht.1, ht.2.trans h.2⟩,
          fun h ↦ ⟨start_le_clock_of_mem_row R i ht h.1, clock_le_stop_of_mem_row R i ht h.2⟩⟩
      by_cases hx : z.2 ∈ (R i).spatial <;> by_cases hy : z.1 ∈ Ioc (R i).start (R i).stop <;>
        by_cases hw : ω ∈ A i <;> simp [hx, hy, hw, he, Set.piecewise, SimpleFunc.coe_piecewise]
    · rintro ⟨l, p⟩ hlp hne
      apply indicator_of_notMem
      intro hp
      have ht' : z.1 ∈ Ioc (endpointClock R l) (endpointClock R (l + 1)) := hp.1
      have hl : l = j := by
        rcases lt_trichotomy l j with h | h | h
        · exact False.elim (not_lt_of_ge (ht'.2.trans (endpointClock_mono R (Nat.succ_le_of_lt h))) ht.1)
        · exact h
        · exact False.elim (not_lt_of_ge (ht.2.trans (endpointClock_mono R (Nat.succ_le_of_lt h))) ht'.1)
      have hp' : spatialSignature R z.2 = e.symm p := hp.2.2
      exact hne (Prod.ext hl (by
        change p = e (spatialSignature R z.2)
        rw [hp', Equiv.apply_symm_apply]))
  · have hout (i : ℕ × Fin (Fintype.card (Finset ι)))
        (hi : i ∈ Finset.range L ×ˢ Finset.univ) : z ∉ (Q i.1 i.2).region := by
      intro h
      have hi' := Finset.mem_range.mp (Finset.mem_product.mp hi).1
      exact hz ⟨h.2.1, (endpointClock_mono R (Nat.zero_le i.1)).trans_lt h.1.1,
        h.1.2.trans (endpointClock_mono R (Nat.succ_le_of_lt hi'))⟩
    rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hout i hi) _]
    by_cases hBz : z.2 ∈ B
    · rw [indicator_of_mem hBz]
      have hsum : (∑ i, a i * ((A i) ×ˢ (R i).region).indicator (fun _ ↦ (1 : ℝ)) (ω, z)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hi : (ω, z) ∉ (A i) ×ˢ (R i).region := by
          intro hh
          apply hz
          refine ⟨hBz, ?_, ?_⟩
          · rw [endpointClock_zero]
            exact (R i).nonneg_start.trans_lt hh.2.1.1
          · rw [show endpointClock R L = _ from endpointClock_last R]
            exact hh.2.1.2.trans (Finset.le_max' _ _ (stop_mem_endpointSet R i))
        simp [indicator_of_notMem hi]
      rw [hsum, walshAmplitudeClip_zero hb]
    · rw [indicator_of_notMem hBz]

end SBM
