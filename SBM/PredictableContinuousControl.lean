import SBM.PredictableConvolution
import SBM.WalshMartingale
import Mathlib.Topology.Instances.Rat

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- On a deterministic time interval, a continuous adapted scalar process
times a deterministic spatial weight has a predictable version given by
the process itself on the strict-left interval and zero outside it. -/
theorem StochasticBasis.predictable_continuousControl
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (F : StochasticBasis Ω P)
    {s T : ℝ} (hs : 0 ≤ s) (X : ℝ → Ω → ℝ) (w : ℝ → ℝ)
    (hXm : ∀ r ∈ Icc s T, Measurable[F.filtration r] (X r))
    (hXc : ∀ ω, ContinuousOn (fun r => X r ω) (Icc s T)) (hw : Measurable w) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime =>
      if z.2.1 ∈ Ioc s T then X z.2.1 z.1 * w z.2.2 else 0) := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let r (i : ℕ) : ℝ := q i
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  let good (n i : ℕ) (p : SpaceTime) : Prop :=
    p.1 ∈ Ioc s T ∧ s < r i ∧ r i < p.1 ∧ p.1 - r i < ε n
  have hgood (n i : ℕ) : MeasurableSet (good n i) := by
    change MeasurableSet ({p : SpaceTime | p.1 ∈ Ioc s T} ∩
      ({p : SpaceTime | s < r i} ∩ ({p | r i < p.1} ∩ {p | p.1 - r i < ε n})))
    exact (measurable_fst measurableSet_Ioc).inter
      ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt (measurable_fst.sub measurable_const) measurable_const)))
  have hcover (n : ℕ) (p : SpaceTime) (hp : p.1 ∈ Ioc s T) : ∃ i, good n i p := by
    obtain ⟨a, ha, hlt⟩ := exists_rat_btwn
      (max_lt hp.1 (sub_lt_self p.1 (hε n)) : max s (p.1 - ε n) < p.1)
    obtain ⟨i, rfl⟩ := hq a
    exact ⟨i, hp, (le_max_left _ _).trans_lt ha, hlt,
      by have hh := (le_max_right s (p.1 - ε n)).trans_lt ha; linarith⟩
  let select (n : ℕ) (p : SpaceTime) (hp : p.1 ∈ Ioc s T) := Nat.find (hcover n p hp)
  let cell (n i : ℕ) := {p | good n i p} \ ⋃ j : Fin i, {p | good n j p}
  have hcell (n i : ℕ) : MeasurableSet (cell n i) :=
    (hgood n i).diff (MeasurableSet.iUnion fun j : Fin i => hgood n j)
  have hselect (n : ℕ) (p : SpaceTime) (hp : p.1 ∈ Ioc s T) (i : ℕ) :
      select n p hp = i ↔ p ∈ cell n i := by
    rw [Nat.find_eq_iff]
    simp only [cell, mem_diff, mem_setOf_eq, mem_iUnion, not_exists]
    exact and_congr_right fun _ => ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j, hj⟩⟩
  let Xn (n : ℕ) (z : Ω × SpaceTime) :=
    if hp : z.2.1 ∈ Ioc s T then X (r (select n z.2 hp)) z.1 else 0
  let S : Set (Ω × SpaceTime) := {z | z.2.1 ∈ Ioc s T}
  have hS : MeasurableSet S := by
    have h := F.predictable_spaceTime
      ((measurableSet_Ioc : MeasurableSet (Ioc s T)).prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)))
    convert h using 1
    ext z
    exact ⟨fun h => ⟨hs.trans_lt h.1, h, mem_univ _⟩, fun h => h.2.1⟩
  have hXn (n : ℕ) : Measurable (Xn n) := by
    intro A hA
    let E (i : ℕ) := {z : Ω × SpaceTime | 0 < z.2.1 ∧ z.2 ∈ cell n i} ∩
      futureEvent (X (r i) ⁻¹' A) (r i)
    have hE (i : ℕ) : MeasurableSet (E i) := by
      by_cases hi : r i ∈ Icc s T
      · exact (F.predictable_spaceTime (hcell n i)).inter
          (F.predictable_futureEvent _ _ (hs.trans hi.1) (hXm _ hi hA))
      · have he : E i = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          have hz' := hz.1.2.1
          exact hi ⟨hz'.2.1.le, hz'.2.2.1.le.trans hz'.1.2⟩
        rw [he]
        exact MeasurableSet.empty
    have he : Xn n ⁻¹' A = (⋃ i, E i) ∪ (if (0 : ℝ) ∈ A then Sᶜ else ∅) := by
      ext z
      by_cases hz : z.2.1 ∈ Ioc s T
      · have hn : z ∉ (if (0 : ℝ) ∈ A then Sᶜ else ∅) := by
          split
          · exact not_not_intro hz
          · exact notMem_empty _
        simp only [Xn, dif_pos hz, mem_preimage, mem_union, hn, or_false, mem_iUnion]
        refine ⟨fun h => ⟨select n z.2 hz, ?_⟩, ?_⟩
        · have hc := (hselect n z.2 hz _).mp rfl
          exact ⟨⟨hs.trans_lt hz.1, hc⟩, h, hc.1.2.2.1, mem_univ _⟩
        · intro h
          obtain ⟨i, hi⟩ := h
          rw [(hselect n z.2 hz _).mpr hi.1.2]
          exact hi.2.1
      · have hn : z ∉ ⋃ i, E i := by
          intro he
          obtain ⟨i, hi⟩ := mem_iUnion.mp he
          exact hz hi.1.2.1.1
        simp only [Xn, dif_neg hz, mem_preimage, mem_union, hn, false_or]
        by_cases h0 : (0 : ℝ) ∈ A
        · rw [if_pos h0]
          exact iff_of_true h0 (show z ∈ Sᶜ from hz)
        · rw [if_neg h0]
          exact iff_of_false h0 (notMem_empty _)
    rw [he]
    exact (MeasurableSet.iUnion hE).union (by split <;> [exact hS.compl; exact MeasurableSet.empty])
  let Xc (z : Ω × SpaceTime) := if z.2.1 ∈ Ioc s T then X z.2.1 z.1 else 0
  have hXcM : Measurable Xc := by
    apply measurable_of_tendsto_metrizable hXn
    rw [tendsto_pi_nhds]
    intro z
    by_cases hz : z.2.1 ∈ Ioc s T
    · let R n := r (select n z.2 hz)
      have hg (n : ℕ) := Nat.find_spec (hcover n z.2 hz)
      have hR (n : ℕ) : R n ∈ Icc s T := ⟨(hg n).2.1.le, (hg n).2.2.1.le.trans hz.2⟩
      have hRlim : Tendsto R atTop (𝓝[Icc s T] z.2.1) := by
        rw [tendsto_nhdsWithin_iff, tendsto_iff_dist_tendsto_zero]
        refine ⟨squeeze_zero (g := ε) (fun _ => dist_nonneg) (fun n => ?_) ?_, ?_⟩
        · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hg n).2.2.1), neg_sub]
          exact (hg n).2.2.2.le
        · simpa [ε] using (tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
        · exact Eventually.of_forall hR
      simpa only [Xn, Xc, dif_pos hz, if_pos hz, R, Function.comp_apply] using
        ((hXc z.1 z.2.1 ⟨hz.1.le, hz.2⟩).tendsto.comp hRlim)
    · simpa only [Xn, Xc, dif_neg hz, if_neg hz] using tendsto_const_nhds
  have hW : Measurable (fun z : Ω × SpaceTime => if 0 < z.2.1 then w z.2.2 else 0) := by
    intro A hA
    let Z : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ (univ : Set SpaceTime)}
    have hZ : MeasurableSet Z := F.predictable_spaceTime MeasurableSet.univ
    have he : (fun z : Ω × SpaceTime => if 0 < z.2.1 then w z.2.2 else 0) ⁻¹' A =
        {z | 0 < z.2.1 ∧ z.2 ∈ Prod.snd ⁻¹' (w ⁻¹' A)} ∪
          (if (0 : ℝ) ∈ A then Zᶜ else ∅) := by
      ext z
      by_cases hz : 0 < z.2.1 <;> by_cases h0 : (0 : ℝ) ∈ A <;> simp [Z, hz, h0]
    rw [he]
    exact (F.predictable_spaceTime (measurable_snd (hw hA))).union
      (by split <;> [exact hZ.compl; exact MeasurableSet.empty])
  convert hXcM.mul hW using 1
  ext z
  by_cases hz : z.2.1 ∈ Ioc s T
  · simp only [Xc, if_pos hz, if_pos (hs.trans_lt hz.1)]
  · simp only [Xc, if_neg hz, zero_mul]

end SBM
