import SBM.CanonicalTerminalSourceHistory

open MeasureTheory Set Filter Finset
open SBM.SelectionSourceBudget SBM.SelectionPacking SBM.SelectionSampler
open SBM.SelectionSignProjection

namespace SBM

/-- The finite deterministic clock partitions its positive interval
into disjoint right-closed source slots. -/
theorem exists_internal_source_slot {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    {N : ℕ} (hrN : r ≤ sourceGridClock m N) :
    ∃ j : Fin N, r ∈ Ioc (sourceGridClock m j) (sourceGridClock m (j.val+1)) := by
  classical
  have hs : ∃ k : ℕ, r ≤ sourceGridClock m k := ⟨N,hrN⟩
  let k := Nat.find hs
  have hkN : k ≤ N := Nat.find_min' hs hrN
  have hk₀ : k ≠ 0 := by
    intro h
    have hh : r ≤ sourceGridClock m k := Nat.find_spec hs
    rw [h] at hh
    exact hr.not_ge hh
  let j : Fin N := ⟨k-1, (Nat.sub_lt (Nat.pos_of_ne_zero hk₀) (by norm_num : 0 < 1)).trans_le hkN⟩
  have hj : j.val+1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀)
  have hjk : j.val < Nat.find hs := by
    change j.val < k
    omega
  exact ⟨j,lt_of_not_ge (Nat.find_min hs hjk), by rw [hj]; exact Nat.find_spec hs⟩

theorem internal_source_slot_unique {m r : ℝ} (hm : 0 < m) {j k : ℕ}
    (hj : r ∈ Ioc (sourceGridClock m j) (sourceGridClock m (j+1)))
    (hk : r ∈ Ioc (sourceGridClock m k) (sourceGridClock m (k+1))) : j = k := by
  have hc : Monotone (sourceGridClock m) :=
    monotone_nat_of_le_succ fun j => le_add_of_nonneg_right hm.le
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (hk.1.not_ge (hj.2.trans (hc h)))
  · exact h
  · exact False.elim (hj.1.not_ge (hk.2.trans (hc h)))

namespace RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η D : ℝ} {w : ℝ → ℝ} {slots : ℕ} {hw : Measurable w}
variable {hunit : (∫ y, w y ^ 2) = 1} {d : BoundedPredictableField F}
variable {U : Signs slots → RegularizedReplayState W η d}

set_option maxHeartbeats 2000000 in
/-- After the freeze, the deterministic future-source sum is exactly
the actual terminal replay source in centered coordinates. -/
theorem terminal_source_eq_future_history
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n : ℕ)
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (H : RegularizedFiniteReplayHistory W η p.mesh D 1 p.mesh_pos d w slots hw hunit
      (fun i V => p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform i) U)
    (hSlot : ∀ j < n, schedule.slot j < slots)
    (hClock : ∀ j, sourceGridClock p.mesh (schedule.slot j) = gridTime p.mesh j)
    (hwR : ∀ y, 2 < |y| → w y = 0)
    (e : Signs slots) (ω : Ω) (i : Fin n)
    (H' : History p.mesh β K n i)
    (hSel : ∀ j < n, j ∈ H'.selected ↔ ω ∈
      (p.regularizedProposal schedule β K n (H.state e (schedule.slot j)).field
        (H.state e (schedule.slot j)).field_predictable uniform hUniform (schedule.slot j)).selected)
    (hPiece : ∀ j z, H'.piece j z =
        (Ioc (gridTime p.mesh j) (gridTime p.mesh j + p.mesh) ×ˢ (univ : Set ℝ)).indicator
          (fun y : SpaceTime => (U e).source ω y.1 y.2)
          (originalCoordinates p.mesh H'.centers i z)) :
    let s := gridTime p.mesh i + p.mesh
    ∀ r x, s < r → H'.futureSource (r-s, x-H'.centers i) = (U e).source ω r x := by
  classical
  intro s r x hr
  have hc : Monotone (sourceGridClock p.mesh) :=
    monotone_nat_of_le_succ fun j => le_add_of_nonneg_right p.mesh_pos.le
  have hStrict : StrictMono (sourceGridClock p.mesh) :=
    strictMono_nat_of_lt_succ fun j => lt_add_of_pos_right _ p.mesh_pos
  have hs : 0 ≤ s := by
    change 0 ≤ gridTime p.mesh i + p.mesh
    have hm := p.mesh_pos
    unfold gridTime
    positivity
  have hr₀ := hs.trans_lt hr
  have hP (j : ℕ) : H'.piece j (r-s,x-H'.centers i) =
      (Ioc (gridTime p.mesh j) (gridTime p.mesh j+p.mesh) ×ˢ (univ : Set ℝ)).indicator
        (fun z : SpaceTime => (U e).source ω z.1 z.2) (r,x) := by
    rw [hPiece]
    have he : originalCoordinates p.mesh H'.centers i (r-s,x-H'.centers i) = (r,x) := by
      unfold originalCoordinates
      dsimp only [s]
      congr 1 <;> ring
    rw [he]
  have hNone (j : ℕ) (h : r ∉ Ioc (gridTime p.mesh j) (gridTime p.mesh j + p.mesh)) :
      H'.piece j (r-s,x-H'.centers i) = 0 := by
    rw [hP]
    exact indicator_of_notMem (fun hz => h hz.1) _
  by_cases hrN : r ≤ sourceGridClock p.mesh slots
  · obtain ⟨k,hk⟩ := exists_internal_source_slot p.mesh_pos hr₀ hrN
    by_cases hActive : ∃ j < n, schedule.slot j = k
    · obtain ⟨j,hj,hjk⟩ := hActive
      have hjTime : r ∈ Ioc (gridTime p.mesh j) (gridTime p.mesh j+p.mesh) := by
        rw [← hClock j, hjk]
        exact hk
      have hij : i.val < j := by
        by_contra! hn
        have he := hc (schedule.strictMono_slot.monotone hn)
        have hh : gridTime p.mesh j + p.mesh ≤ s := by
          change gridTime p.mesh j + p.mesh ≤ gridTime p.mesh i + p.mesh
          rw [← hClock j, ← hClock i.val]
          exact add_le_add_right he _
        exact hr.not_ge (hjTime.2.trans hh)
      have hOther (j' : ℕ) (hne : j' ≠ j) : H'.piece j' (r-s,x-H'.centers i) = 0 := by
        apply hNone
        intro h
        have h' : r ∈ Ioc (sourceGridClock p.mesh (schedule.slot j'))
            (sourceGridClock p.mesh (schedule.slot j'+1)) := by
          change r ∈ Ioc (sourceGridClock p.mesh (schedule.slot j'))
            (sourceGridClock p.mesh (schedule.slot j') + p.mesh)
          rwa [hClock]
        exact hne (schedule.strictMono_slot.injective (internal_source_slot_unique p.mesh_pos h'
          (show r ∈ Ioc (sourceGridClock p.mesh (schedule.slot j))
            (sourceGridClock p.mesh (schedule.slot j+1)) from hjk ▸ hk)))
      by_cases hjS : j ∈ H'.selected
      · unfold History.futureSource
        rw [Finset.sum_eq_single j (fun a _ ha => hOther a ha) (fun h => False.elim
          (h (Finset.mem_filter.2 ⟨hjS,hij⟩))), hP]
        exact indicator_of_mem (show (r,x) ∈ Ioc (gridTime p.mesh j)
          (gridTime p.mesh j+p.mesh) ×ˢ (univ : Set ℝ) from ⟨hjTime,mem_univ _⟩) _
      · unfold History.futureSource
        rw [Finset.sum_eq_zero (fun a ha => hOther a (fun h => hjS (h ▸ (Finset.mem_filter.mp ha).1)))]
        have hOff : ω ∉ (p.regularizedProposal schedule β K n (H.state e k).field
            (H.state e k).field_predictable uniform hUniform k).selected := by
          intro h
          exact hjS ((hSel j hj).2 (hjk ▸ h))
        exact (H.terminal_source_zero_outside_slot_bump e k hwR ω hk x (Or.inl hOff)).symm
    · have hOff : ω ∉ (p.regularizedProposal schedule β K n (H.state e k).field
          (H.state e k).field_predictable uniform hUniform k).selected := by
        unfold ProposalParameters.regularizedProposal
        rw [dif_neg hActive]
        exact notMem_empty _
      unfold History.futureSource
      rw [Finset.sum_eq_zero]
      · exact (H.terminal_source_zero_outside_slot_bump e k hwR ω hk x (Or.inl hOff)).symm
      · intro j hj
        apply hNone
        intro h
        have h' : r ∈ Ioc (sourceGridClock p.mesh (schedule.slot j))
            (sourceGridClock p.mesh (schedule.slot j+1)) := by
          change r ∈ Ioc (sourceGridClock p.mesh (schedule.slot j))
            (sourceGridClock p.mesh (schedule.slot j) + p.mesh)
          rwa [hClock]
        exact hActive ⟨j,mem_range.mp (H'.selected_le (Finset.mem_filter.mp hj).1),
          internal_source_slot_unique p.mesh_pos h' hk⟩
  · have hCtrl : (U e).control ω r x = 0 := by
      rw [← H.terminal e]
      exact H.control_zero_after e slots le_rfl ω r x (lt_of_not_ge hrN)
    unfold History.futureSource
    rw [Finset.sum_eq_zero]
    · simp [RegularizedReplayState.source,regularizedDriftSource,hCtrl]
    · intro j hj
      apply hNone
      intro h
      have hj' : j < n := mem_range.mp (H'.selected_le (Finset.mem_filter.mp hj).1)
      have hUpper : gridTime p.mesh j + p.mesh ≤ sourceGridClock p.mesh slots := by
        rw [← hClock j]
        exact hc (hSlot j hj')
      exact hrN (h.2.trans hUpper)

end RegularizedFiniteReplayHistory
end SBM
