import SBM.RegularizedFiniteReplayHistory
import SBM.ChronologicalReplaySelectionLaw
import SBM.RegularizedGridAlignment
import SBM.RegularizedReplayPolicyTransport
import SBM.ChronologicalReplayObservationLaw
import SBM.CanonicalSourceExpectation
import SBM.ChronologicalSourceSecondMoment
import SBM.ReferenceSourceIntegrability
import SBM.RegularizedSourceTransport
import SBM.RegularizedCanonicalSlotAlignment
import SBM.SelectedBrownianLaw

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Classical BigOperators
open SBM.SelectionSampler SBM.SelectionSignLaw SBM.SelectionSignProjection
open SBM.SelectionSourceBudget SBM.SelectionSignedSourceMass

namespace SBM

/-- The tent-start deterministic part on the chosen filtered basis. -/
noncomputable def BoundedPredictableField.tentHeat
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : StochasticBasis Ω P) : BoundedPredictableField F :=
  BoundedPredictableField.freeHeat tent continuous_tent.measurable (R := 1) (fun y => by
    rw [abs_of_nonneg (tent_nonneg y)]
    exact tent_le_one y)

variable {Ω Seed : Type} [MeasurableSpace Ω] [MeasurableSpace Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {ν : Measure Seed} [IsProbabilityMeasure ν]

set_option maxHeartbeats 1700000 in
/-- For a fixed regularization, the canonical chronological replay
after a fair sign choice has the reference finite-dimensional field
law at positive times. The canonical base contains the shared proposal
seed and common noise, and its law is independent of the sign array. -/
theorem WhiteNoise.exists_canonicalRegularizedReplay (W : WhiteNoise F) {η D R Rw : ℝ}
    (hη : 0 < η) (hD : 0 < D)
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n N : ℕ)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hw : LipschitzWith Lw w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hU : ∀ T : ℝ, ∃ M : ℝ, ∀ z : SpaceTime, z.1 ≤ T →
      Integrable (fun ω => u ω z.1 z.2 ^ 2) P ∧ (∫ ω, u ω z.1 z.2 ^ 2 ∂P) ≤ M)
    (hum : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω)
    {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed) (hseedLaw : HasLaw seed ν P)
    (readUniform : ℕ → Seed → ℝ) (hRead : ∀ j, Measurable (readUniform j)) :
    let policy (i : ℕ) (V : RegularizedReplayState (canonicalWhiteNoise.withAuxiliary ν) η
        (BoundedPredictableField.tentHeat (gaussianNoiseBasis.withAuxiliary ν))) :=
      p.regularizedProposal schedule β K n V.field V.field_predictable (fun j => readUniform j ∘ auxiliarySnd)
        (fun j => (hRead j).comp (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))) i
    ∃ U : Signs N → RegularizedReplayState (canonicalWhiteNoise.withAuxiliary ν) η
        (BoundedPredictableField.tentHeat (gaussianNoiseBasis.withAuxiliary ν)),
      (∃ history : RegularizedFiniteReplayHistory (canonicalWhiteNoise.withAuxiliary ν)
          η p.mesh D 1 p.mesh_pos (BoundedPredictableField.tentHeat (gaussianNoiseBasis.withAuxiliary ν))
          w N hw.continuous.measurable hunit policy U,
        (∀ i : Fin N,
          ((fairSigns N).prod (auxiliaryMeasure gaussianNoiseMeasure ν))
              {a | a.2 ∈ (policy i (history.state a.1 i)).selected} =
            P (p.regularizedProposal schedule β K n u hu (fun j => readUniform j ∘ seed)
              (fun j => (hRead j).comp hseed) i).selected) ∧
        Nonempty (RegularizedCanonicalSlotAlignment W (auxiliaryMeasure gaussianNoiseMeasure ν)
          η p.mesh D u w N
          (fun i => (p.regularizedProposal schedule β K n u hu (fun j => readUniform j ∘ seed)
            (fun j => (hRead j).comp hseed) i).selected)
          (fun i => (p.regularizedProposal schedule β K n u hu (fun j => readUniform j ∘ seed)
            (fun j => (hRead j).comp hseed) i).center)
          (fun e i => (policy i (history.state e i)).selected)
          (fun e i => (policy i (history.state e i)).center)
          (fun e => (U e).field) (fun e => (U e).control))) ∧
      (∀ e a s x, (s, x) ∉ Ioc 0 (sourceGridClock p.mesh N) ×ˢ
          Icc (-(1 + Real.sqrt p.mesh * R)) (1 + Real.sqrt p.mesh * R) → (U e).control a s x = 0) ∧
      (∀ e e' i, i ≤ N → (∀ j : Fin N, j.val < i → e j = e' j) →
        ∀ t > 0, t ≤ sourceGridClock p.mesh i → ∀ x,
          ∀ᵐ a ∂auxiliaryMeasure gaussianNoiseMeasure ν, (U e).field a t x = (U e').field a t x) ∧
      (∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
        ((fairSigns N).prod (auxiliaryMeasure gaussianNoiseMeasure ν)).map
          (fun a i => (U a.1).field a.2 (site i).1 (site i).2) =
        P.map (fun ω i => u ω (site i).1 (site i).2)) ∧
      ((∀ x, 0 ≤ w x) → ∀ (φ : ℝ → ℝ), Measurable φ → ∀ B ≥ 0, (∀ x, |φ x| ≤ B) →
        let clock := sourceGridClock p.mesh
        let law := (fairSigns N).prod (auxiliaryMeasure gaussianNoiseMeasure ν)
        let tested (i : Fin N) (t : ℝ) := fun a : Signs N × AuxiliarySample gaussianNoiseMeasure ν =>
          ∫ r in clock i..t, ∫ x, φ x * regularizedDriftSource η (U a.1).control (U a.1).field a.2 r x
        (∀ (i : Fin N) t, t ∈ Icc (clock i) (clock (i + 1)) →
          ∀ᵐ a ∂law, |tested i t a| ≤ B * p.mesh) ∧
        (∀ i j : Fin N, i.val < j.val →
          (∫ a, tested i (clock (i + 1)) a * tested j (clock (j + 1)) a ∂law) = 0) ∧
        ∀ (i : Fin N) t, t ∈ Icc (clock i) (clock (i + 1)) →
          let primitive (a : Signs N × AuxiliarySample gaussianNoiseMeasure ν) :=
            ∫ r in 0..t, ∫ x, φ x * regularizedDriftSource η (U a.1).control (U a.1).field a.2 r x
          MemLp primitive 2 law ∧
            (∫ a, primitive a ^ 2 ∂law) ≤ 2 * (i.val + 1) * (B * p.mesh) ^ 2) := by
  classical
  intro policy
  let uniform : ℕ → Ω → ℝ := fun j => readUniform j ∘ seed
  let hUniform (j : ℕ) : Measurable[F.filtration 0] (uniform j) := (hRead j).comp hseed
  let ref (i : ℕ) := p.regularizedProposal schedule β K n u hu uniform hUniform i
  obtain ⟨Y, H, L, k, hH, hτ, hY, hY₀, hHi, hControlPred, hSlotSupp, hReject, hForm, hCond, hCancel, hCenter, hBudget,
    hLm, hLp, hQ, W', hW',
    hMild, hSeed, hMom, hFull, hRef, hMarg, hBase, hLocalMeas, hLocalBounds, hLocalStart, hLocalSum, hLocalAdapted, hLocalWalsh⟩ :=
    W.exists_referenceGrid_signExperiment hη p.mesh_pos hD N (fun i => (ref i).selected)
      (fun i => (ref i).selected_measurable) (fun i => (ref i).center)
      (fun i => (ref i).center_measurable) (fun i => (ref i).center_bound)
      hw hR hw₀ hunit hRw hwb u hu hU hum hseed
  let G := gaussianNoiseBasis.withAuxiliary ν
  let W₀ := canonicalWhiteNoise.withAuxiliary ν
  let d₀ := BoundedPredictableField.tentHeat G
  let X := AuxiliarySample gaussianNoiseMeasure ν
  let uniform₀ : ℕ → X → ℝ := fun j => readUniform j ∘ auxiliarySnd
  let hUniform₀ (j : ℕ) : Measurable[G.filtration 0] (uniform₀ j) :=
    (hRead j).comp (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
  obtain ⟨replay, hInit, hCausal, hFwd⟩ := W₀.exists_regularizedGridReplay (D := D) hη p.mesh_pos d₀
    hw hR hw₀ hunit hRw hwb
    (fun i V => p.regularizedProposal schedule β K n V.field V.field_predictable uniform₀ hUniform₀ i)
  let U (e : Signs N) := replay (extendSigns e) N
  have hClock : Monotone (sourceGridClock p.mesh) := by
    apply monotone_nat_of_le_succ
    intro i
    exact le_add_of_nonneg_right p.mesh_pos.le
  have hSupp (e : Signs N) (i : ℕ) : ∀ a r x, (r, x) ∉ Ioc 0 (sourceGridClock p.mesh i) ×ˢ
      Icc (-(1 + Real.sqrt p.mesh * R)) (1 + Real.sqrt p.mesh * R) →
      (replay (extendSigns e) i).control a r x = 0 := by
    induction i with
    | zero => simpa only [hInit] using fun _ _ _ _ => (rfl : (0 : ℝ) = 0)
    | succ i ih =>
      intro a r x h
      let V := replay (extendSigns e) i
      let q := p.regularizedProposal schedule β K n V.field V.field_predictable uniform₀ hUniform₀ i
      obtain ⟨B, _, _, Z, _, hCtrl, _⟩ := hFwd (extendSigns e) i
      rw [hCtrl a r x, ih a r x (fun h' => h ⟨Ioc_subset_Ioc le_rfl (hClock (Nat.le_succ i)) h'.1, h'.2⟩), zero_add]
      unfold selectedReplayControl
      split
      · rename_i hgate
        have htime : r ∈ Ioc 0 (sourceGridClock p.mesh (i + 1)) :=
          ⟨(hClock (Nat.zero_le i)).trans_lt hgate.2.1.1, hgate.2.1.2⟩
        have hout : 1 + Real.sqrt p.mesh * R < |x| := by
          exact lt_of_not_ge fun hx => h ⟨htime, abs_le.mp hx⟩
        have hCenter (a : X) : |q.center a| ≤ 1 := q.center_bound a
        have hx : |x| ≤ |x - q.center a| + |q.center a| := by
          simpa only [sub_add_cancel] using abs_add_le (x - q.center a) (q.center a)
        have hs := Real.sqrt_pos.mpr p.mesh_pos
        have hd : R < |(x - q.center a) / Real.sqrt p.mesh| := by
          rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]
          linarith [hCenter a, hx, hout]
        change clippedTiltDrift _ _ * sourceBump p.mesh (q.center a) w x = 0
        rw [sourceBump, hw₀ _ hd, mul_zero, mul_zero]
      · rfl
  have hCausalFinal : ∀ e e' i, i ≤ N → (∀ j : Fin N, j.val < i → e j = e' j) →
      ∀ t > 0, t ≤ sourceGridClock p.mesh i → ∀ x,
        ∀ᵐ a ∂auxiliaryMeasure gaussianNoiseMeasure ν, (U e).field a t x = (U e').field a t x := by
    intro e e' i hi he t ht ht' x
    have hPrefix : replay (extendSigns e) i = replay (extendSigns e') i := by
      apply hCausal
      intro j hj
      have hjN := hj.trans_le hi
      simpa only [extendSigns, dif_pos hjN] using he ⟨j, hjN⟩ hj
    have hStep (e : Signs N) (i : ℕ) : ∀ t > 0, t ≤ sourceGridClock p.mesh i → ∀ x,
        ∀ᵐ a ∂auxiliaryMeasure gaussianNoiseMeasure ν,
          (replay (extendSigns e) i).field a t x = (replay (extendSigns e) (i + 1)).field a t x := by
      obtain ⟨_, _, _, _, _, _, h⟩ := hFwd (extendSigns e) i
      exact h
    have h (e : Signs N) := regularizedGridReplay_ae_at_prefix p.mesh_pos.le
      (replay (extendSigns e)) (hStep e) hi t ht ht' x
    have he₀ := h e
    rw [hPrefix] at he₀
    exact he₀.symm.trans (h e')
  let density (e : Signs N) := chronologicalDensity (fun i => L i (extendSigns e i)) N
  let P' (e : Signs N) := likelihoodMeasure P (density e)
  let ψ (e : Signs N) : Ω → X := (W' e).canonicalAuxiliarySample seed
  have hfin (e : Signs N) : IsFiniteMeasure (P' e) := by
    letI := hQ e
    infer_instance
  have hSeed' (e : Signs N) : HasLaw seed ν (P' e) := by
    exact ⟨(hseed.mono (F.filtration.le _) le_rfl).aemeasurable, (hSeed e).trans hseedLaw.map_eq⟩
  have hψ (e : Signs N) : MeasurePreserving (ψ e) (P' e) (auxiliaryMeasure gaussianNoiseMeasure ν) := by
    letI := hQ e
    exact (W' e).measurePreserving_canonicalAuxiliarySample hseed (hSeed' e)
  let b (e : Signs N) (i : ℕ) := selectedReplayControl (ref i).selected (sourceGridClock p.mesh i) p.mesh
    (signValue (extendSigns e i) * tilt D / Real.sqrt p.mesh) (fun ω => sourceBump p.mesh ((ref i).center ω) w)
    (Y i) (fun ω => sourceStopTime p.mesh (sourceGridClock p.mesh i) D (fun r => Y i r ω) (H i ω))
  have hAlign (e : Signs N) :
      (∀ᵐ ω ∂P' e, ∀ r x, (U e).control (ψ e ω) r x = chronologicalFieldSum (b e) N ω r x) ∧
      (∀ t > 0, ∀ x, ∀ᵐ ω ∂P' e, (U e).field (ψ e ω) t x = u ω t x) := by
    letI := hQ e
    let F' := F.ofLikelihood (hLm e) (hLp e)
    let d' := BoundedPredictableField.tentHeat F'
    have hF (r : ℝ) (hr : 0 ≤ r) : Measurable[F'.filtration r, G.filtration r] (ψ e) :=
      (W' e).measurable_canonicalAuxiliarySample_filtration hseed (hSeed' e) hr
    have hNoise (r : Rectangle) : (W' e).value r =ᵐ[P' e] W₀.value r ∘ ψ e := EventuallyEq.rfl
    have hD0 : d'.val = d₀.val ∘ ψ e := rfl
    let V (i : ℕ) := (replay (extendSigns e) i).pullback (hψ e) hF hNoise hD0
    let fwd (i : ℕ) := p.regularizedProposal (F := F') schedule β K n (V i).field (V i).field_predictable
      uniform hUniform i
    have hclock (i : ℕ) : 0 ≤ sourceGridClock p.mesh i := by
      induction i with
      | zero => exact le_rfl
      | succ i hi => exact add_nonneg hi p.mesh_pos.le
    have hBound : ∀ x y, |sourceBump p.mesh x w y| ≤ p.mesh ^ (-(1 / 4 : ℝ)) * Rw := by
      intro x y
      rw [sourceBump, abs_mul, abs_of_nonneg (Real.rpow_nonneg p.mesh_pos.le _)]
      exact mul_le_mul_of_nonneg_left (hwb _) (Real.rpow_nonneg p.mesh_pos.le _)
    have hRefPolicy (i : ℕ) :
        (p.regularizedProposal (F := F') schedule β K n u hu uniform hUniform i).selected = (ref i).selected ∧
        (p.regularizedProposal (F := F') schedule β K n u hu uniform hUniform i).center = (ref i).center := by
      simpa only [id_eq, preimage_id, Function.comp_id, ref] using
        p.regularizedProposal_comp (F := F) (G := F') schedule β K n i id u hu hu uniform hUniform hUniform
    have he := (W' e).regularizedGridReplay_eq_reference (D := D) hη p.mesh_pos N d' (extendSigns e)
      hw.continuous.measurable hunit (mul_nonneg (Real.rpow_nonneg p.mesh_pos.le _) hRw) hBound u (b e) V
      (congrArg (fun f : Field X => f ∘ ψ e) (hInit (extendSigns e)))
      (fun i => ⟨(ref i).selected, (ref i).selected_measurable, (ref i).center,
        (ref i).center_measurable, (ref i).center_bound⟩) fwd
      (fun i _ he => by
        obtain ⟨hA, hX⟩ := hRefPolicy i
        have h := p.regularizedProposal_congr_history (F := F') schedule β K n i hu (V i).field_predictable
          uniform hUniform he
        rw [hA, hX] at h
        exact h) ?_ ?_ N le_rfl
    · refine ⟨he.2.mono fun _ h r y => (h r y).symm, ?_⟩
      intro t ht x
      exact ((V N).ae_field_eq_of_control hη (he.2.mono fun _ h r y _ => h r y)
        hu (hMom e) (hFull e) t ht x).mono fun _ h => h.symm
    · intro i hi
      obtain ⟨B, hBc, hBe, Z, hZ, hY', hτ'⟩ := hRef e i hi
      refine ⟨B, hBc, hBe, Z, hZ, ?_⟩
      simp only [b, hY', hτ']
    · intro i _
      exact (replay (extendSigns e) i).exists_policySlot_pullback (replay (extendSigns e) (i + 1))
        (hψ e) hF hNoise hD0 p schedule β K n i (extendSigns e i) uniform₀ hUniform₀
        hw.continuous.measurable hunit (hclock i) (by
          obtain ⟨B, hBc, hBe, Z, hZ, hControl, _⟩ := hFwd (extendSigns e) i
          exact ⟨B, hBc, hBe, Z, hZ, hControl⟩)
  refine ⟨U, ?_, fun e => hSupp e N, hCausalFinal, ?_, ?_⟩
  · obtain ⟨history, hh⟩ := regularizedFiniteReplayHistory_of_infinite W₀ p.mesh_pos d₀
      hw.continuous.measurable hunit N policy replay hInit hCausal hFwd
    have hSlot (e : Signs N) (i : Fin N) :
        (ψ e ⁻¹' (policy i (history.state e i)).selected : Set Ω) =ᵐ[P' e] (ref i).selected ∧
        (policy i (history.state e i)).center ∘ ψ e =ᵐ[P' e] (ref i).center := by
      letI := hQ e
      let F' := F.ofLikelihood (hLm e) (hLp e)
      let d' := BoundedPredictableField.tentHeat F'
      have hF (r : ℝ) (hr : 0 ≤ r) : Measurable[F'.filtration r, G.filtration r] (ψ e) :=
        (W' e).measurable_canonicalAuxiliarySample_filtration hseed (hSeed' e) hr
      have hNoise (r : Rectangle) : (W' e).value r =ᵐ[P' e] W₀.value r ∘ ψ e := EventuallyEq.rfl
      have hD0 : d'.val = d₀.val ∘ ψ e := rfl
      let V := (history.state e i).pullback (hψ e) hF hNoise hD0
      let Fwd := p.regularizedProposal (F := F') schedule β K n V.field V.field_predictable uniform hUniform i
      have hUp (j : ℕ) : uniform₀ j ∘ ψ e = uniform j := rfl
      have hUm (j : ℕ) : Measurable[F'.filtration 0] (uniform₀ j ∘ ψ e) :=
        (hUniform₀ j).comp (hF 0 le_rfl)
      have he := p.regularizedProposal_comp (F := G) (G := F') schedule β K n i (ψ e)
        (history.state e i).field (history.state e i).field_predictable V.field_predictable uniform₀ hUniform₀ hUm
      have hSelect : Fwd.selected = ψ e ⁻¹' (policy i (history.state e i)).selected := by
        simpa only [V, Fwd, policy, hUp, uniform₀] using he.1
      have hCenter : Fwd.center = (policy i (history.state e i)).center ∘ ψ e := by
        simpa only [V, Fwd, policy, hUp, uniform₀] using he.2
      have hPrefixMatch : ∀ t > 0, t ≤ sourceGridClock p.mesh i → ∀ x,
          (fun ω => V.field ω t x) =ᵐ[P' e] fun ω => u ω t x := by
        intro t ht hti x
        have hStep (j : ℕ) : ∀ t > 0, t ≤ sourceGridClock p.mesh j → ∀ x,
            ∀ᵐ a ∂auxiliaryMeasure gaussianNoiseMeasure ν,
              (replay (extendSigns e) j).field a t x = (replay (extendSigns e) (j + 1)).field a t x := by
          obtain ⟨_, _, _, _, _, _, h⟩ := hFwd (extendSigns e) j
          exact h
        have ha := regularizedGridReplay_ae_at_prefix p.mesh_pos.le (replay (extendSigns e))
          hStep i.isLt.le t ht hti x
        have he := ha.comp_tendsto (hψ e).quasiMeasurePreserving.tendsto_ae
        change (fun ω => (history.state e i).field (ψ e ω) t x) =ᵐ[P' e] fun ω => u ω t x
        rw [show history.state e i = replay (extendSigns e) i from congrFun (congrFun hh e) i]
        exact he.trans ((hAlign e).2 t ht x)
      have h := p.regularizedProposal_congr_history (F := F') schedule β K n i V.field_predictable hu
        uniform hUniform hPrefixMatch
      have hRef := p.regularizedProposal_comp (F := F) (G := F') schedule β K n i id u hu hu uniform hUniform hUniform
      have hr : (p.regularizedProposal (F := F') schedule β K n u hu uniform hUniform i).selected = (ref i).selected := by
        simpa only [id_eq, preimage_id, Function.comp_id, ref] using hRef.1
      have hr' : (p.regularizedProposal (F := F') schedule β K n u hu uniform hUniform i).center =
          (ref i).center := by
        simpa only [id_eq, Function.comp_id, ref] using hRef.2
      exact ⟨(EventuallyEq.of_eq hSelect.symm).trans (h.1.trans (EventuallyEq.of_eq hr)),
        (EventuallyEq.of_eq hCenter.symm).trans (h.2.trans (EventuallyEq.of_eq hr'))⟩
    refine ⟨history, ?_, ?_⟩
    · intro i
      exact chronologicalSignChoice_replay_event_probability density hfin ψ hψ
        (fun e => (policy i (history.state e i)).selected)
        (fun e => G.filtration.le _ _ (policy i (history.state e i)).selected_measurable)
        (ref i).selected (F.filtration.le _ _ (ref i).selected_measurable) hMarg
        (fun e => (hSlot e i).1)
    · have hIncrement (i : ℕ) := W.selected_bumpBrownian_law
        (hClock (Nat.zero_le i)) (le_add_of_nonneg_right p.mesh_pos.le)
        p.mesh_pos hR MeasurableSet.univ (by simp : P univ ≠ 0)
        (ref i).center_measurable hw hw₀ hunit (Y i) (hLocalWalsh i)
      exact ⟨{
        likelihood := L
        liftSample := ψ
        coordinate := Y
        occupation := H
        likelihood_measurable := hLocalMeas
        likelihood_bound := hLocalBounds
        likelihood_start := hLocalStart
        likelihood_sum := hLocalSum
        measurePreserving := hψ
        selection_matches := fun e i => (hSlot e i).1
        center_matches := fun e i => (hSlot e i).2
        field_matches := fun e => (hAlign e).2
        control_matches := fun e => (hAlign e).1
        occupation_formula := hH
        occupation_integrable := hHi
        coordinate_continuous := hY
        coordinate_adapted := hLocalAdapted
        coordinate_initial := hY₀
        coordinate_increment := fun i => by simpa only [cond_univ] using (hIncrement i).2
        stop_time := hτ
        running_likelihood := hCond
      }⟩
  · intro k site hsite
    apply chronologicalSignChoice_replay_observation_law density hfin ψ hψ
    · apply measurable_from_prod_countable_right
      intro e
      exact measurable_pi_lambda _ fun i => ((U e).field_predictable.mono G.predictable_le le_rfl).comp
        (measurable_id.prodMk (measurable_const (a := site i)))
    · exact measurable_pi_lambda _ fun i => (hu.mono F.predictable_le le_rfl).comp
        (measurable_id.prodMk (measurable_const (a := site i)))
    · exact hMarg
    · intro e
      filter_upwards [ae_all_iff.mpr (fun i => (hAlign e).2 (site i).1 (hsite i) (site i).2)] with ω hω
      exact funext hω
  · intro hwNonneg φ hφ B hB hφB clock law tested
    let src (e : Signs N) := regularizedDriftSource η (U e).control (U e).field
    let reference (e : Signs N) (i : Fin N) := regularizedDriftSource η (b e i) u
    let canTest (i : Fin N) (t : ℝ) (e : Signs N) (a : X) :=
      ∫ r in clock i..t, ∫ x, φ x * src e a r x
    let refTest (i : Fin N) (t : ℝ) (e : Signs N) (ω : Ω) :=
      ∫ r in clock i..t, ∫ x, φ x * reference e i ω r x
    have hs (i : ℕ) : 0 ≤ clock i := hClock (Nat.zero_le i)
    have hPred (e : Signs N) := predictable_regularizedDriftSource η _ _
      (U e).control_predictable (U e).field_predictable
    have hRefPred (e : Signs N) (i : Fin N) :=
      predictable_regularizedDriftSource η _ u (hControlPred e i) hu
    have hTestM (i : Fin N) (t : ℝ) (ht : clock i ≤ t) (e : Signs N) : Measurable (canTest i t e) :=
      (G.measurable_testedSourcePrimitive ((hs i).trans ht) ht _ (hPred e) hφ).mono (G.filtration.le _) le_rfl
    have hSourceMatch (e : Signs N) :
        (fun z : Ω × SpaceTime => src e (ψ e z.1) z.2.1 z.2.2) =ᵐ[noiseProductMeasure (P' e)]
          fun z => regularizedDriftSource η (chronologicalFieldSum (b e) N) u z.1 z.2.1 z.2.2 := by
      have hbase : Measurable (fun z : Ω × SpaceTime => (ψ e z.1, z.2)) :=
        ((hψ e).measurable.comp measurable_fst).prodMk measurable_snd
      letI := hQ e
      exact regularizedSource_ae_of_pointwise η ((U e).control ∘ ψ e) (chronologicalFieldSum (b e) N)
        ((U e).field ∘ ψ e) u
        (((U e).control_predictable.mono G.predictable_le le_rfl).comp hbase)
        (Finset.measurable_sum _ fun i _ => (hControlPred e i).mono F.predictable_le le_rfl)
        (((U e).field_predictable.mono G.predictable_le le_rfl).comp hbase)
        (hu.mono F.predictable_le le_rfl) (hAlign e).1 (hAlign e).2
    have hTestEq (i : Fin N) (t : ℝ) (ht : t ∈ Icc (clock i) (clock (i + 1))) (e : Signs N) :
        canTest i t e ∘ ψ e =ᵐ[P' e] refTest i t e := by
      have he := testedSourcePrimitive_ae_of_product (P := P' e) (hs i) ht.1 (src e ∘ ψ e)
        (regularizedDriftSource η (chronologicalFieldSum (b e) N) u) (hSourceMatch e) φ
      refine he.trans (EventuallyEq.of_eq ?_)
      funext ω
      dsimp only [refTest, reference]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (clock i) t) measurableSet_Ioc] with r hr
      have hSlot : r ∈ Ioc (clock i) (clock (i + 1)) := ⟨hr.1, hr.2.trans ht.2⟩
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change φ x * (chronologicalFieldSum (b e) N ω r x * regularizedCoeff η (u ω r x)) = _
        rw [show chronologicalFieldSum (b e) N ω r x = b e i ω r x from
          chronological_sum_on_slot clock hClock (fun j => b e j ω r x) N
            (fun j _ hj => by
              unfold b selectedReplayControl
              exact if_neg (fun hz => hj hz.2.1)) i.isLt hSlot]
        rfl
    have hRefBound (i : Fin N) (t : ℝ) (ht : t ∈ Icc (clock i) (clock (i + 1))) (e : Signs N) :
        ∀ᵐ ω ∂P' e, |refTest i t e ω| ≤ B * p.mesh :=
      (hBudget hwNonneg e i t ht φ hφ B hB hφB).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    have hBound (i : Fin N) (t : ℝ) (ht : t ∈ Icc (clock i) (clock (i + 1))) :
        ∀ᵐ a ∂law, |tested i t a| ≤ B * p.mesh := by
      exact fairSign_ae_bound_of_fixedSign P' ψ hψ (canTest i t) (hTestM i t ht.1) (refTest i t)
        (hTestEq i t ht) (hRefBound i t ht)
    have hOrth (i j : Fin N) (hij : i.val < j.val) :
        (∫ a, tested i (clock (i + 1)) a * tested j (clock (j + 1)) a ∂law) = 0 := by
      let ti := clock (i + 1)
      let tj := clock (j + 1)
      have hi : ti ∈ Icc (clock i) (clock (i + 1)) := ⟨hClock (Nat.le_succ _), le_rfl⟩
      have hj : tj ∈ Icc (clock j) (clock (j + 1)) := ⟨hClock (Nat.le_succ _), le_rfl⟩
      have hProdBound (e : Signs N) : ∀ᵐ ω ∂P' e,
          |refTest i ti e ω * refTest j tj e ω| ≤ (B * p.mesh) ^ 2 := by
        filter_upwards [hRefBound i ti hi e, hRefBound j tj hj e] with ω hiω hjω
        rw [abs_mul, sq]
        exact mul_le_mul hiω hjω (abs_nonneg _) (mul_nonneg hB p.mesh_pos.le)
      have hTransport := fairSign_integral_of_fixedSign P' ψ hψ
        (fun e a => canTest i ti e a * canTest j tj e a)
        (fun e => (hTestM i ti hi.1 e).mul (hTestM j tj hj.1 e))
        (fun e ω => refTest i ti e ω * refTest j tj e ω)
        (fun e => (hTestEq i ti hi e).mul (hTestEq j tj hj e)) hProdBound
      change (∫ a : Signs N × X, canTest i ti a.1 a.2 * canTest j tj a.1 a.2 ∂law) = 0
      rw [hTransport]
      apply hCenter j (refTest i ti) ?_ ?_ (B * p.mesh) (mul_nonneg hB p.mesh_pos.le)
        (fun e => hBudget hwNonneg e i ti hi φ hφ B hB hφB) φ hφ B hB hφB
      · intro e
        exact (F.measurable_testedSourcePrimitive (hs (i + 1)) hi.1 _ (hRefPred e i) hφ).mono
          (F.filtration.mono (hClock hij)) le_rfl
      · intro e e' he
        simp only [refTest, reference, b, extendSigns, dif_pos i.isLt, he i hij]
    refine ⟨hBound, hOrth, ?_⟩
    intro i t ht primitive
    let μ := auxiliaryMeasure gaussianNoiseMeasure ν
    let Xj (j : ℕ) : Signs N × X → ℝ :=
      if hj : j < N then tested ⟨j, hj⟩ (clock (j + 1)) else 0
    let rate (e : Signs N) (a : X) (r : ℝ) := ∫ x, φ x * src e a r x
    let S (a : Signs N × X) := (∑ j ∈ Finset.range i.val, Xj j a) + tested i t a
    let R (a : Signs N × X) := ∫ r in 0..t, rate a.1 a.2 r
    have htN : t ≤ clock N := ht.2.trans (hClock i.isLt)
    have htm : 0 ≤ t := (hs i).trans ht.1
    have hEnd (j : Fin N) : clock (j + 1) ∈ Icc (clock j) (clock (j + 1)) :=
      ⟨hClock (Nat.le_succ _), le_rfl⟩
    have hXm (j : ℕ) : Measurable (Xj j) := by
      by_cases hj : j < N
      · rw [show Xj j = tested ⟨j, hj⟩ (clock (j + 1)) from dif_pos hj]
        exact measurable_from_prod_countable_right fun e => hTestM ⟨j, hj⟩ _ (hEnd ⟨j, hj⟩).1 e
      · rw [show Xj j = 0 from dif_neg hj]
        exact measurable_const
    have hXB (j : ℕ) : ∀ᵐ a ∂law, |Xj j a| ≤ B * p.mesh := by
      by_cases hj : j < N
      · simpa only [Xj, dif_pos hj] using hBound ⟨j, hj⟩ _ (hEnd ⟨j, hj⟩)
      · exact ae_of_all _ fun a => by simp [Xj, dif_neg hj, mul_nonneg hB p.mesh_pos.le]
    have hXorth (j k : ℕ) (hjk : j < k) : (∫ a, Xj j a * Xj k a ∂law) = 0 := by
      by_cases hk : k < N
      · simpa only [Xj, dif_pos hk, dif_pos (hjk.trans hk)] using
          hOrth ⟨j, hjk.trans hk⟩ ⟨k, hk⟩ hjk
      · simp [Xj, dif_neg hk]
    have hRateI (e : Signs N) : ∀ᵐ a ∂μ, IntervalIntegrable (rate e a) volume 0 (clock N) := by
      have hSrc := (U e).integrableSource_of_support hη.le (fun a r x _ hr => hSupp e N a r x hr)
      have hi := integrable_testedSourceRate_mul (P := μ) (s := 0) (t := clock N) le_rfl (src e)
        ((hPred e).mono G.predictable_le le_rfl) hSrc.1 (A := fun _ => 1) measurable_const hφ
        (K := 1) zero_le_one (ae_of_all _ fun _ => by simp) hφB
      have hI := hi.swap.prod_right_ae
      filter_upwards [hI] with a ha
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs N)).2
      simpa only [rate, one_mul] using ha
    have hR : Measurable R := measurable_from_prod_countable_right fun e =>
      (G.measurable_testedSourcePrimitive htm htm (src e) (hPred e) hφ).mono (G.filtration.le _) le_rfl
    have hm : MeasurableSet {a : Signs N × X | R a = S a} :=
      measurableSet_eq_fun hR ((Finset.measurable_sum _ fun j _ => hXm j).add
        (measurable_from_prod_countable_right fun e => hTestM i t ht.1 e))
    have hEq : R =ᵐ[law] S := by
      apply (Measure.ae_prod_iff_ae_ae hm).2
      exact ae_of_all _ fun e => (hRateI e).mono fun a ha => by
        have h := testedSourcePrimitive_eq_slotSum clock hClock rfl (rate e a) ht.1 htN ha
        change R (e, a) = S (e, a)
        simp only [R, S, h]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hjN := (Finset.mem_range.mp hj).trans i.isLt
        simp only [Xj, dif_pos hjN, tested, rate, src]
    have hSq : (fun a => R a ^ 2) =ᵐ[law] fun a => S a ^ 2 :=
      hEq.mono fun _ ha => congrArg (fun x : ℝ => x ^ 2) ha
    have hS := chronological_sourcePrimitive_secondMoment Xj (tested i t) i.val (mul_nonneg hB p.mesh_pos.le)
      hXm (measurable_from_prod_countable_right fun e => hTestM i t ht.1 e) hXB (hBound i t ht) hXorth
    refine ⟨(memLp_two_iff_integrable_sq hR.aestronglyMeasurable).2 (hS.1.congr hSq.symm), ?_⟩
    exact (integral_congr_ae hSq).le.trans hS.2

end SBM
