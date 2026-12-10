import SBM.CanonicalTerminalComparisonBudget
import SBM.TerminalFourFieldResponse

open Filter MeasureTheory Set
open SBM.SelectionSourceBudget SBM.SelectionPacking SBM.SelectionSampler
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η D : ℝ} {w : ℝ → ℝ} {slots : ℕ} {hw : Measurable w}
variable {hunit : (∫ y, w y ^ 2) = 1} {d : BoundedPredictableField F}
variable {U : Signs slots → RegularizedReplayState W η d}

/-- The terminal source budgets hold on the actual common-noise
space with its fair-sign seed. The deterministic center can be
chosen separately on each start-measurable center cell. -/
theorem selected_response_source_budgets
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n : ℕ)
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (H : RegularizedFiniteReplayHistory W η p.mesh D 1 p.mesh_pos d w slots hw hunit
      (fun i V => p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform i) U)
    (hSlot : ∀ j < n, schedule.slot j < slots)
    (hClock : ∀ j, sourceGridClock p.mesh (schedule.slot j) = gridTime p.mesh j)
    (hm₁ : p.mesh ≤ 1) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hnorm : (n : ℝ)*p.mesh ≤ 1/4)
    (hη : 0 ≤ η) (hD : 0 < D) (hw₀ : ∀ y, 0 ≤ w y) (hwR : ∀ y, 2 < |y| → w y = 0)
    (i : Fin n)
    (hVar : ∀ (e : Signs slots) (j : Fin slots), ∀ᵐ ω ∂P, signValue (e j) *
        (∫ r in sourceGridClock p.mesh j..sourceGridClock p.mesh j+p.mesh,
          ∫ x, (U e).source ω r x) ≤ p.mesh) :
    let Q := auxiliaryMeasure P (fairSigns slots)
    let ii : Fin slots := ⟨schedule.slot i, hSlot i i.isLt⟩
    let q (e : Signs slots) := p.regularizedProposal schedule β K n (H.state e ii).field
      (H.state e ii).field_predictable uniform hUniform ii
    let a := sourceGridClock p.mesh (ii.val+1)
    let S (z : AuxiliarySample P (fairSigns slots)) (r x : ℝ) :=
      max (-(U (forceSign z.2 ii true)).source z.1 r x) 0 +
        max ((U (forceSign z.2 ii false)).source z.1 r x) 0
    ∀ᵐ z ∂Q, z.1 ∈ (q z.2).selected →
      ∀ {t θ L center}, a ≤ t → p.mesh + (t-a) ≤ 1 → θ ≤ 1/2 → 1 ≤ L →
      |center-(q z.2).center z.1| ≤ Real.sqrt p.mesh →
      (∫ v in Ioc a t ×ˢ (univ : Set ℝ), |S z v.1 v.2| ∂intensity) ≤ 1/2 ∧
      (∫ v in Ioc a t ×ˢ {x : ℝ | |x-center| ≤ L * (p.mesh+(t-a)) ^ θ},
          |S z v.1 v.2| ∂intensity) ≤
        (2*K) * (2 * (L+3)) ^ β * (p.mesh+(t-a)) ^ (θ*β) := by
  intro Q ii q a S
  have hAll := ae_all_iff.2 fun e => H.terminal_forced_comparison_source_budgets p schedule β K n uniform hUniform
    hSlot hClock hm₁ hβ hK hnorm hη hD hw₀ hwR e i hVar
  have hLift := (measurePreserving_auxiliary_fst (P := P) (ν := fairSigns slots)).quasiMeasurePreserving.ae hAll
  have ha : gridTime p.mesh i + p.mesh = a := by
    change _ = sourceGridClock p.mesh (schedule.slot i) + p.mesh
    rw [hClock]
  filter_upwards [hLift] with z hz
  intro hSel t θ L center hat ht hθ hL hc
  have he := hz z.2
  have hEnd : a + (t-a) = t := by ring
  have h := he hSel (sub_nonneg.mpr hat) (show t-a ≤ 1-p.mesh by linarith) hθ hL hc
  simpa only [ha, hEnd, responseRadius, S, auxiliaryFst] using h

set_option maxHeartbeats 1300000 in
/-- Apply the packed history budgets to the actual four-field response source. -/
theorem selected_four_field_source_budgets
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n : ℕ)
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (H : RegularizedFiniteReplayHistory W η p.mesh D 1 p.mesh_pos d w slots hw hunit
      (fun i V => p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform i) U)
    (hSlot : ∀ j < n, schedule.slot j < slots)
    (hClock : ∀ j, sourceGridClock p.mesh (schedule.slot j) = gridTime p.mesh j)
    (hm₁ : p.mesh ≤ 1) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hnorm : (n : ℝ)*p.mesh ≤ 1/4)
    (hη : 0 ≤ η) (hD : 0 < D) (hw₀ : ∀ y, 0 ≤ w y) (hwR : ∀ y, 2 < |y| → w y = 0)
    (i : Fin n)
    (hVar : ∀ (e : Signs slots) (j : Fin slots), ∀ᵐ ω ∂P, signValue (e j) *
        (∫ r in sourceGridClock p.mesh j..sourceGridClock p.mesh j+p.mesh,
          ∫ x, (U e).source ω r x) ≤ p.mesh)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns slots))}
    {VPlus VMinus : RegularizedReplayState (W.withAuxiliary (fairSigns slots)) η d'}
    {T : ℝ} {f : ℝ → ℝ}
    (A : TerminalFourFieldResponse (W.withAuxiliary (fairSigns slots)) η
      (sourceGridClock p.mesh ((schedule.slot i)+1)) T f VPlus VMinus)
    (hV : ∀ (z : AuxiliarySample P (fairSigns slots)) r x,
      sourceGridClock p.mesh ((schedule.slot i)+1) < r →
        VPlus.control z r x = 0 ∧ VMinus.control z r x = 0)
    (hTerminal : ∀ (z : AuxiliarySample P (fairSigns slots)) r x, 0 < r →
      let ii : Fin slots := ⟨schedule.slot i, hSlot i i.isLt⟩
      A.plus.source z r x = (U (forceSign z.2 ii true)).source z.1 r x ∧
        A.minus.source z r x = (U (forceSign z.2 ii false)).source z.1 r x) :

    let Q := auxiliaryMeasure P (fairSigns slots)
    let ii : Fin slots := ⟨schedule.slot i, hSlot i i.isLt⟩
    let q (e : Signs slots) := p.regularizedProposal schedule β K n (H.state e ii).field
      (H.state e ii).field_predictable uniform hUniform ii
    let a := sourceGridClock p.mesh (ii.val+1)
    ∀ᵐ z ∂Q, z.1 ∈ (q z.2).selected →
      ∀ {t θ L center}, a ≤ t → p.mesh + (t-a) ≤ 1 → θ ≤ 1/2 → 1 ≤ L →
      |center-(q z.2).center z.1| ≤ Real.sqrt p.mesh →
      (∫ v in Ioc a t ×ˢ (univ : Set ℝ), |A.source z v.1 v.2| ∂intensity) ≤ 1/2 ∧
      (∫ v in Ioc a t ×ˢ {x : ℝ | |x-center| ≤ L * (p.mesh+(t-a)) ^ θ},
          |A.source z v.1 v.2| ∂intensity) ≤
        (2*K) * (2 * (L+3)) ^ β * (p.mesh+(t-a)) ^ (θ*β) := by
  intro Q ii q a
  have ha : 0 ≤ a := by
    have hNonneg (k : ℕ) : 0 ≤ sourceGridClock p.mesh k := by
      induction k with
      | zero => exact le_rfl
      | succ _ ih => exact add_nonneg ih p.mesh_pos.le
    exact hNonneg _
  let S (z : AuxiliarySample P (fairSigns slots)) (r x : ℝ) :=
    max (-(U (forceSign z.2 ii true)).source z.1 r x) 0 +
      max ((U (forceSign z.2 ii false)).source z.1 r x) 0
  have hDense (z : AuxiliarySample P (fairSigns slots)) {r : ℝ} (x : ℝ) (hr : a < r) :
      A.source z r x = S z r x := by
    obtain ⟨hp,hm⟩ := hV z r x hr
    obtain ⟨htp,htm⟩ := hTerminal z r x (ha.trans_lt hr)
    rw [A.source_eq_of_frozen z r x hp hm, htp, htm]
  have hB := H.selected_response_source_budgets p schedule β K n uniform hUniform hSlot hClock
    hm₁ hβ hK hnorm hη hD hw₀ hwR i hVar
  filter_upwards [hB] with z hz
  intro hSel t θ L center hat ht hθ hL hc
  obtain ⟨hg,hl⟩ := hz hSel hat ht hθ hL hc
  have eqIntegral (B : Set ℝ) : (∫ v in Ioc a t ×ˢ B, |A.source z v.1 v.2| ∂intensity) =
      ∫ v in Ioc a t ×ˢ B, |S z v.1 v.2| ∂intensity := by
    apply integral_congr_ae
    have hTime : ∀ᵐ v ∂intensity.restrict (Ioc a t ×ˢ B), v.1 ∈ Ioc a t :=
      (ae_restrict_mem (μ := intensity) (measurable_fst measurableSet_Ioc)).filter_mono
        (ae_mono (Measure.restrict_mono (fun v hv => hv.1) le_rfl))
    filter_upwards [hTime] with v hv
    rw [hDense z v.2 hv.1]
  exact ⟨(eqIntegral univ).trans_le hg, (eqIntegral _).trans_le hl⟩

end SBM.RegularizedFiniteReplayHistory
