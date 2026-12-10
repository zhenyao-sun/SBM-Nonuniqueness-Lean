import SBM.MeasurableProposalSampler
import SBM.RegularizedGridReplay
import SBM.SelectionProtocolGrid
import SBM.PredictableHistory

open MeasureTheory Set Filter Function
open scoped Classical
open SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionProtocolGrid

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

private theorem measurable_proposal_history_section {S : Type} [MeasurableSpace S]
    {u : Field S} {t : ℝ}
    (hu : Measurable (fun z : S × SpaceTime => if z.2.1 ≤ t then u z.1 z.2.1 z.2.2 else 0)) :
    Measurable (fun z : S × ℝ => u z.1 t z.2) := by
  have hp : Measurable (fun z : S × ℝ => (z.1, (t, z.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have h := hu.comp hp
  change Measurable (fun z : S × ℝ => if t ≤ t then u z.1 t z.2 else 0) at h
  simpa only [if_pos (le_rfl : t ≤ t)] using h

private theorem measurable_proposal_reads {S : Type} [MeasurableSpace S]
    (p : ProposalParameters) {v : S → ℝ → ℝ} (hv : Measurable (Function.uncurry v))
    {uniform : S → ℝ} (hUniform : Measurable uniform) :
    MeasurableSet {s | (s, uniform s) ∈ inverseDomain (fun s => p.rowCDF (v s))} ∧
    Measurable (fun s => generalizedInverse (fun s => p.rowCDF (v s)) (s, uniform s)) := by
  have hV (s : S) : Measurable (v s) := hv.comp ((measurable_const (a := s)).prodMk measurable_id)
  have hC := p.rowCDF_measurable_sections hv
  exact ⟨(measurable_id.prodMk hUniform) (inverseDomain_measurable hC),
    (generalizedInverse_measurable (fun s => p.rowCDF_continuous (hV s))
      (fun s => p.rowCDF_mono (hV s)) (fun s _ ht => p.rowCDF_left _ ht) hC).comp
      (measurable_id.prodMk hUniform)⟩

/-- At time zero the proposal reads the prescribed tent. Subsequent
grid observations use the current field. -/
noncomputable def regularizedProposalRow (m : ℝ) (u : Field Ω) (j : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  if j = 0 then tent x else u ω (sourceGridClock m j) x

theorem StochasticBasis.measurable_regularizedProposalRow (F : StochasticBasis Ω P)
    {m : ℝ} (hm : 0 ≤ m) (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)) (j : ℕ) :
    Measurable[(F.filtration (sourceGridClock m j)).prod inferInstance]
      (Function.uncurry (regularizedProposalRow m u j)) := by
  have ht : 0 ≤ sourceGridClock m j := by
    induction j with
    | zero => exact le_rfl
    | succ k hk => exact add_nonneg hk hm
  let t := sourceGridClock m j
  by_cases hj : j = 0
  · change Measurable[(F.filtration t).prod inferInstance]
      (fun z : Ω × ℝ => if j = 0 then tent z.2 else u z.1 (sourceGridClock m j) z.2)
    rw [show (fun z : Ω × ℝ => if j = 0 then tent z.2 else u z.1 (sourceGridClock m j) z.2) =
      tent ∘ Prod.snd from funext fun z => if_pos hj]
    exact continuous_tent.measurable.comp measurable_snd
  · have h := @measurable_proposal_history_section Ω (F.filtration t) u t (F.measurable_history ht u hu)
    change Measurable[(F.filtration t).prod inferInstance]
      (fun z : Ω × ℝ => if j = 0 then tent z.2 else u z.1 t z.2)
    simpa only [if_neg hj] using h

/-- The actual regularized proposal uses the same cumulative inverse
and chronological packing decision as the archived field-grid sampler. -/
noncomputable def SelectionSampler.ProposalParameters.regularizedCandidate
    (p : ProposalParameters) (place : ℕ → ℕ) (hPlace : Monotone place) (β K : ℝ) (n : ℕ) (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (i : ℕ) : RegularizedReplayProposal F (sourceGridClock p.mesh (place i)) 1 := by
  classical
  let C (j : ℕ) (ω : Ω) := p.rowCDF (regularizedProposalRow p.mesh u (place j) ω)
  let A (j : ℕ) : Set Ω := {ω | (ω, uniform j ω) ∈ inverseDomain (C j)}
  let X (j : ℕ) (ω : Ω) := generalizedInverse (C j) (ω, uniform j ω)
  let S : Set Ω := {ω | i ∈ gridAccepted A X n p.mesh β K ω}
  have hm : Monotone (sourceGridClock p.mesh) := by
    apply monotone_nat_of_le_succ
    intro j
    exact le_add_of_nonneg_right p.mesh_pos.le
  have hrow (j : ℕ) := F.measurable_regularizedProposalRow p.mesh_pos.le u hu (place j)
  have hAX (j : ℕ) := @measurable_proposal_reads Ω (F.filtration (sourceGridClock p.mesh (place j))) p
    (regularizedProposalRow p.mesh u (place j)) (hrow j) (uniform j)
    ((hUniform j).mono (F.filtration.mono (hm (Nat.zero_le (place j)))) le_rfl)
  refine ⟨S, ?_, X i, (hAX i).2, ?_⟩
  · by_cases hi : i < n
    · exact selectionEvent_measurable_at_start hi _ _ _
        (fun j hj => F.filtration.mono (hm (hPlace hj)) _ (hAX j).1)
        (fun j hj => (hAX j).2.mono (F.filtration.mono (hm (hPlace hj))) le_rfl)
    · have hEmpty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
        hi (lt_of_mem_accepted h)
      rw [hEmpty]
      exact @MeasurableSet.empty Ω (F.filtration (sourceGridClock p.mesh (place i)))
  · intro ω
    have hJ (x : Ω) : Measurable (regularizedProposalRow p.mesh u (place i) x) :=
      ((hrow i).mono (sup_le_sup (MeasurableSpace.comap_mono (F.filtration.le _)) le_rfl) le_rfl).comp
        ((measurable_const (a := x)).prodMk measurable_id)
    by_cases h : (ω, uniform i ω) ∈ inverseDomain (C i)
    · exact abs_le.mpr (generalizedInverse_support (fun x => p.rowCDF_continuous (hJ x)) h)
    · simp only [X, generalizedInverse, if_neg h, abs_zero, zero_le_one]

set_option maxHeartbeats 900000 in
/-- Matching fixed-site observations on the past grid gives matching
proposal centers and acceptance events on the same initial uniforms. -/
theorem SelectionSampler.ProposalParameters.regularizedCandidate_congr_history [SigmaFinite P]
    (p : ProposalParameters) (place : ℕ → ℕ) (hPlace : Monotone place) (β K : ℝ) (n : ℕ) {i : ℕ} (hi : i < n)
    {u v : Field Ω}
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hv : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (he : ∀ t > 0, t ≤ sourceGridClock p.mesh (place i) → ∀ x, ∀ᵐ ω ∂P, u ω t x = v ω t x) :
    (p.regularizedCandidate place hPlace β K n u hu uniform hUniform i).selected =ᵐ[P]
      (p.regularizedCandidate place hPlace β K n v hv uniform hUniform i).selected ∧
    (p.regularizedCandidate place hPlace β K n u hu uniform hUniform i).center =ᵐ[P]
      (p.regularizedCandidate place hPlace β K n v hv uniform hUniform i).center := by
  classical
  have hm : Monotone (sourceGridClock p.mesh) := by
    apply monotone_nat_of_le_succ
    intro j
    exact le_add_of_nonneg_right p.mesh_pos.le
  have hrow (j : ℕ) (hj : j ≤ i) : ∀ᵐ ω ∂P,
      regularizedProposalRow p.mesh u (place j) ω =ᵐ[volume] regularizedProposalRow p.mesh v (place j) ω := by
    by_cases hj₀ : place j = 0
    · exact ae_of_all _ fun ω => ae_of_all _ fun x => by simp [regularizedProposalRow, hj₀]
    have hpos : 0 < sourceGridClock p.mesh (place j) := by
      have h1 : 1 ≤ place j := Nat.pos_of_ne_zero hj₀
      have hclock : sourceGridClock p.mesh 1 = p.mesh := zero_add _
      exact (hclock.symm ▸ p.mesh_pos).trans_le (hm h1)
    have hmu := (F.measurable_regularizedProposalRow p.mesh_pos.le u hu (place j)).mono
      (sup_le_sup (MeasurableSpace.comap_mono (F.filtration.le _)) le_rfl) le_rfl
    have hmv := (F.measurable_regularizedProposalRow p.mesh_pos.le v hv (place j)).mono
      (sup_le_sup (MeasurableSpace.comap_mono (F.filtration.le _)) le_rfl) le_rfl
    have hMeas : MeasurableSet {z : Ω × ℝ | regularizedProposalRow p.mesh u (place j) z.1 z.2 =
        regularizedProposalRow p.mesh v (place j) z.1 z.2} := measurableSet_eq_fun hmu hmv
    apply (Measure.ae_ae_comm (μ := P) (ν := volume) hMeas).mpr
    apply ae_of_all
    intro x
    simpa only [regularizedProposalRow, if_neg hj₀] using he _ hpos (hm (hPlace hj)) x
  have hcdf : ∀ᵐ ω ∂P, ∀ j ≤ i, p.rowCDF (regularizedProposalRow p.mesh u (place j) ω) =
      p.rowCDF (regularizedProposalRow p.mesh v (place j) ω) := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : j ≤ i
    · exact (hrow j hj).mono fun _ h _ => p.rowCDF_congr_ae h
    · exact ae_of_all _ fun _ h => (hj h).elim
  constructor
  · filter_upwards [hcdf] with ω hω
    apply propext
    apply gridAccepted_mem_of_prefix hi p.mesh β K
    · intro j hj
      change (0 < uniform j ω ∧ uniform j ω ≤ p.rowCDF (regularizedProposalRow p.mesh u (place j) ω) 1) ↔
        (0 < uniform j ω ∧ uniform j ω ≤ p.rowCDF (regularizedProposalRow p.mesh v (place j) ω) 1)
      rw [hω j hj]
    · intro j hj
      unfold generalizedInverse
      simp only [inverseDomain, mem_setOf_eq, hω j hj]
  · filter_upwards [hcdf] with ω hω
    change generalizedInverse (fun z => p.rowCDF (regularizedProposalRow p.mesh u (place i) z)) (ω, uniform i ω) =
      generalizedInverse (fun z => p.rowCDF (regularizedProposalRow p.mesh v (place i) z)) (ω, uniform i ω)
    unfold generalizedInverse
    simp only [inverseDomain, mem_setOf_eq, hω i le_rfl]

/-- The proposal is computed pointwise from field rows and uniform seeds,
so it commutes with filtered realization of those inputs. -/
theorem SelectionSampler.ProposalParameters.regularizedCandidate_comp
    {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} {G : StochasticBasis Ξ Q}
    (p : ProposalParameters) (place : ℕ → ℕ) (hPlace : Monotone place) (β K : ℝ) (n : ℕ) (i : ℕ) (ψ : Ξ → Ω)
    (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hu' : Measurable[G.predictable] (fun z : Ξ × SpaceTime => u (ψ z.1) z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (hUniform' : ∀ j, Measurable[G.filtration 0] (uniform j ∘ ψ)) :
    (p.regularizedCandidate place hPlace β K n (fun ξ => u (ψ ξ)) hu' (fun j => uniform j ∘ ψ) hUniform' i).selected =
      ψ ⁻¹' (p.regularizedCandidate place hPlace β K n u hu uniform hUniform i).selected ∧
    (p.regularizedCandidate place hPlace β K n (fun ξ => u (ψ ξ)) hu' (fun j => uniform j ∘ ψ) hUniform' i).center =
      (p.regularizedCandidate place hPlace β K n u hu uniform hUniform i).center ∘ ψ := by
  classical
  let C (j : ℕ) (ω : Ω) := p.rowCDF (regularizedProposalRow p.mesh u (place j) ω)
  let A (j : ℕ) : Set Ω := {ω | (ω, uniform j ω) ∈ inverseDomain (C j)}
  let X (j : ℕ) (ω : Ω) := generalizedInverse (C j) (ω, uniform j ω)
  constructor
  · change {ξ | i ∈ gridAccepted (fun j => ψ ⁻¹' A j) (fun j => X j ∘ ψ) n p.mesh β K ξ} =
      ψ ⁻¹' {ω | i ∈ gridAccepted A X n p.mesh β K ω}
    rfl
  · rfl

/-- Locate the genuine proposal times among the finer source slots. -/
structure RegularizedProposalSchedule where
  slot : ℕ → ℕ
  strictMono_slot : StrictMono slot

/-- The archived grid starts at time one, with one proposal every four
source slots of dyadic duration. -/
def RegularizedProposalSchedule.dyadic (N : ℕ) : RegularizedProposalSchedule where
  slot j := 2 ^ N + 4 * j
  strictMono_slot := by
    intro j k hjk
    change 2 ^ N + 4 * j < 2 ^ N + 4 * k
    omega

theorem sourceGridClock_eq_mul (m : ℝ) (i : ℕ) : sourceGridClock m i = (i : ℝ) * m := by
  induction i with
  | zero => simp [sourceGridClock]
  | succ i hi => simp [sourceGridClock, hi, Nat.cast_succ, add_mul]

theorem RegularizedProposalSchedule.dyadic_clock (N j : ℕ) :
    sourceGridClock (dyadicRadius N) ((RegularizedProposalSchedule.dyadic N).slot j) =
      gridTime (dyadicRadius N) j := by
  rw [sourceGridClock_eq_mul]
  unfold RegularizedProposalSchedule.dyadic gridTime
  push_cast
  have hp : (2 : ℝ) ^ N * dyadicRadius N = 1 := by
    rw [dyadicRadius, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  rw [add_mul, hp]

private def RegularizedReplayProposal.retime {s t R : ℝ}
    (q : RegularizedReplayProposal F s R) (he : s = t) : RegularizedReplayProposal F t R := he ▸ q

private theorem RegularizedReplayProposal.retime_selected {s t R : ℝ}
    (q : RegularizedReplayProposal F s R) (he : s = t) : (q.retime he).selected = q.selected := by
  cases he
  rfl

private theorem RegularizedReplayProposal.retime_center {s t R : ℝ}
    (q : RegularizedReplayProposal F s R) (he : s = t) : (q.retime he).center = q.center := by
  cases he
  rfl

private theorem RegularizedReplayProposal.eq_of_fields {s R : ℝ}
    {a b : RegularizedReplayProposal F s R} (hA : a.selected = b.selected) (hX : a.center = b.center) : a = b := by
  cases a
  cases b
  cases hA
  cases hX
  rfl

/-- At genuine candidate slots, apply the spatial sampler and pack by
candidate index. The intervening source slots always reject. -/
noncomputable def SelectionSampler.ProposalParameters.regularizedProposal
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n : ℕ) (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (i : ℕ) : RegularizedReplayProposal F (sourceGridClock p.mesh i) 1 := by
  classical
  exact if he : ∃ j < n, schedule.slot j = i then
    (p.regularizedCandidate schedule.slot schedule.strictMono_slot.monotone β K n u hu uniform hUniform he.choose).retime
      (congrArg (sourceGridClock p.mesh) he.choose_spec.2)
  else ⟨∅, @MeasurableSet.empty Ω (F.filtration (sourceGridClock p.mesh i)), fun _ => 0,
    measurable_const, fun _ => by simp⟩

theorem SelectionSampler.ProposalParameters.regularizedProposal_at_candidate
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n j : ℕ) (hj : j < n)
    (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ i, Measurable[F.filtration 0] (uniform i)) :
    p.regularizedProposal schedule β K n u hu uniform hUniform (schedule.slot j) =
      p.regularizedCandidate schedule.slot schedule.strictMono_slot.monotone β K n u hu uniform hUniform j := by
  classical
  have he : ∃ k < n, schedule.slot k = schedule.slot j := ⟨j, hj, rfl⟩
  have hchoose : he.choose = j := schedule.strictMono_slot.injective he.choose_spec.2
  unfold SelectionSampler.ProposalParameters.regularizedProposal
  rw [dif_pos he]
  apply RegularizedReplayProposal.eq_of_fields
  · rw [RegularizedReplayProposal.retime_selected, hchoose]
  · rw [RegularizedReplayProposal.retime_center, hchoose]

/-- Predictable histories that agree at fixed observations produce the
same proposal at every source slot, including the inactive slots. -/
theorem SelectionSampler.ProposalParameters.regularizedProposal_congr_history [SigmaFinite P]
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n i : ℕ)
    {u v : Field Ω}
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hv : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (he : ∀ t > 0, t ≤ sourceGridClock p.mesh i → ∀ x, ∀ᵐ ω ∂P, u ω t x = v ω t x) :
    (p.regularizedProposal schedule β K n u hu uniform hUniform i).selected =ᵐ[P]
      (p.regularizedProposal schedule β K n v hv uniform hUniform i).selected ∧
    (p.regularizedProposal schedule β K n u hu uniform hUniform i).center =ᵐ[P]
      (p.regularizedProposal schedule β K n v hv uniform hUniform i).center := by
  classical
  by_cases hj : ∃ j < n, schedule.slot j = i
  · have he' : ∀ t > 0, t ≤ sourceGridClock p.mesh (schedule.slot hj.choose) →
        ∀ x, ∀ᵐ ω ∂P, u ω t x = v ω t x := by rw [hj.choose_spec.2]; exact he
    simpa only [SelectionSampler.ProposalParameters.regularizedProposal, dif_pos hj,
      RegularizedReplayProposal.retime_selected, RegularizedReplayProposal.retime_center] using
      p.regularizedCandidate_congr_history schedule.slot schedule.strictMono_slot.monotone β K n
        hj.choose_spec.1 hu hv uniform hUniform he'
  · simp only [SelectionSampler.ProposalParameters.regularizedProposal, dif_neg hj]
    exact ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩

/-- Reading proposals commutes with filtered realization, including
the deterministic insertion of inactive slots. -/
theorem SelectionSampler.ProposalParameters.regularizedProposal_comp
    {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} {G : StochasticBasis Ξ Q}
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n i : ℕ) (ψ : Ξ → Ω)
    (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hu' : Measurable[G.predictable] (fun z : Ξ × SpaceTime => u (ψ z.1) z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (hUniform' : ∀ j, Measurable[G.filtration 0] (uniform j ∘ ψ)) :
    (p.regularizedProposal schedule β K n (fun ξ => u (ψ ξ)) hu' (fun j => uniform j ∘ ψ) hUniform' i).selected =
      ψ ⁻¹' (p.regularizedProposal schedule β K n u hu uniform hUniform i).selected ∧
    (p.regularizedProposal schedule β K n (fun ξ => u (ψ ξ)) hu' (fun j => uniform j ∘ ψ) hUniform' i).center =
      (p.regularizedProposal schedule β K n u hu uniform hUniform i).center ∘ ψ := by
  classical
  by_cases hj : ∃ j < n, schedule.slot j = i
  · simpa only [SelectionSampler.ProposalParameters.regularizedProposal, dif_pos hj,
      RegularizedReplayProposal.retime_selected, RegularizedReplayProposal.retime_center] using
      p.regularizedCandidate_comp schedule.slot schedule.strictMono_slot.monotone β K n hj.choose ψ
        u hu hu' uniform hUniform hUniform'
  · simp only [SelectionSampler.ProposalParameters.regularizedProposal, dif_neg hj, preimage_empty,
      Function.comp_def, and_self]

end SBM
