import SBM.ActualComparisonSourceBudget
import SBM.FrozenForcedSelection

open MeasureTheory Set Filter
open SBM.SelectionSourceBudget SBM.SelectionPacking SBM.SelectionSampler
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η D : ℝ} {w : ℝ → ℝ} {slots : ℕ} {hw : Measurable w}
variable {hunit : (∫ y, w y ^ 2) = 1} {d : BoundedPredictableField F}
variable {U : Signs slots → RegularizedReplayState W η d}

set_option maxHeartbeats 2400000 in
/-- The actual later comparison source of the two terminal forced
replays obeys the packed global and local budgets on the selected
event, with the same center read before the forced sign. -/
theorem terminal_forced_comparison_source_budgets
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n : ℕ)
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (H : RegularizedFiniteReplayHistory W η p.mesh D 1 p.mesh_pos d w slots hw hunit
      (fun i V => p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform i) U)
    (hSlot : ∀ j < n, schedule.slot j < slots)
    (hClock : ∀ j, sourceGridClock p.mesh (schedule.slot j) = gridTime p.mesh j)
    (hm₁ : p.mesh ≤ 1) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hnorm : (n : ℝ)*p.mesh ≤ 1/4)
    (hη : 0 ≤ η) (hD : 0 < D) (hw₀ : ∀ y, 0 ≤ w y) (hwR : ∀ y, 2 < |y| → w y = 0)
    (e : Signs slots) (i : Fin n)
    (hVar : ∀ (e : Signs slots) (j : Fin slots), ∀ᵐ ω ∂P, signValue (e j) *
        (∫ r in sourceGridClock p.mesh j..sourceGridClock p.mesh j+p.mesh,
          ∫ x, (U e).source ω r x) ≤ p.mesh) :
    let ii : Fin slots := ⟨schedule.slot i, hSlot i i.isLt⟩
    let ep := forceSign e ii true
    let en := forceSign e ii false
    let q := p.regularizedProposal schedule β K n (H.state e ii).field
      (H.state e ii).field_predictable uniform hUniform ii
    let a := gridTime p.mesh i + p.mesh
    let S (ω : Ω) (z : SpaceTime) :=
      max (-(U ep).source ω z.1 z.2) 0 + max ((U en).source ω z.1 z.2) 0
    ∀ᵐ ω ∂P, ω ∈ q.selected →
      ∀ {t θ L center}, 0 ≤ t → t ≤ 1-p.mesh → θ ≤ 1/2 → 1 ≤ L →
      |center-q.center ω| ≤ Real.sqrt p.mesh →
      (∫ z in Ioc a (a+t) ×ˢ (univ : Set ℝ), |S ω z| ∂intensity) ≤ 1/2 ∧
      (∫ z in Ioc a (a+t) ×ˢ {x : ℝ | |x-center| ≤ L * responseRadius p.mesh t θ},
        |S ω z| ∂intensity) ≤
        (2*K) * (2 * (L+3)) ^ β * (p.mesh+t) ^ (θ*β) := by
  intro ii ep en q a S
  have heP : H.state ep ii = H.state e ii := by
    apply H.agrees_before _ _ ii
    intro j hj
    have hne : j ≠ ii := fun h => hj.ne (congrArg Fin.val h)
    simp only [ep,forceSign,Function.update_of_ne hne]
  have heN : H.state en ii = H.state e ii := by
    apply H.agrees_before _ _ ii
    intro j hj
    have hne : j ≠ ii := fun h => hj.ne (congrArg Fin.val h)
    simp only [en,forceSign,Function.update_of_ne hne]
  have hP := H.exists_terminal_source_history p schedule β K n uniform hUniform hSlot hClock
    hη hD hw₀ hwR ep i (hVar ep)
  have hN := H.exists_terminal_source_history p schedule β K n uniform hUniform hSlot hClock
    hη hD hw₀ hwR en i (hVar en)
  have hPI := ((U ep).integrableSource_of_support hη (H.terminal_control_support hwR ep)).2
  have hNI := ((U en).integrableSource_of_support hη (H.terminal_control_support hwR en)).2
  filter_upwards [hP,hN,hPI,hNI] with ω hp hn hpi hni
  intro hSel t θ L center ht ht₁ hθ hL hc
  obtain ⟨HP,hXP,hSP,hFP⟩ := hp (show ω ∈
    (p.regularizedProposal schedule β K n (H.state ep ii).field
      (H.state ep ii).field_predictable uniform hUniform ii).selected by rw [heP]; exact hSel)
  obtain ⟨HN,hXN,hSN,hFN⟩ := hn (show ω ∈
    (p.regularizedProposal schedule β K n (H.state en ii).field
      (H.state en ii).field_predictable uniform hUniform ii).selected by rw [heN]; exact hSel)
  have hcp : HP.centers i = q.center ω := by
    have h := hXP i i.isLt
    change HP.centers i = (p.regularizedProposal schedule β K n
      (H.state ep ii).field (H.state ep ii).field_predictable uniform hUniform ii).center ω at h
    rwa [heP] at h
  have hcn : HN.centers i = q.center ω := by
    have h := hXN i i.isLt
    change HN.centers i = (p.regularizedProposal schedule β K n
      (H.state en ii).field (H.state en ii).field_predictable uniform hUniform ii).center ω at h
    rwa [heN] at h
  have hSrcP := H.terminal_source_eq_future_history p schedule β K n uniform hUniform hSlot hClock
    hwR ep ω i HP hSP hFP
  have hSrcN := H.terminal_source_eq_future_history p schedule β K n uniform hUniform hSlot hClock
    hwR en ω i HN hSN hFN
  have hEq (r x : ℝ) (hr : a < r) : |S ω (r,x)| =
      comparisonSource HP HN (r-a,x-q.center ω) := by
    have hP' := hSrcP r x hr
    have hN' := hSrcN r x hr
    rw [hcp] at hP'
    rw [hcn] at hN'
    unfold comparisonSource signedPositive
    rw [hP',hN',neg_one_mul,one_mul]
    exact abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have ha : 0 ≤ a := by
    have hm := p.mesh_pos
    dsimp [a,gridTime]
    positivity
  have hm' (e : Signs slots) : Measurable (fun z : SpaceTime => (U e).source ω z.1 z.2) :=
    ((predictable_regularizedDriftSource η _ _ (U e).control_predictable (U e).field_predictable).mono
      F.predictable_le le_rfl).comp (measurable_const.prodMk measurable_id)
  have hSm : Measurable (S ω) :=
    ((hm' ep).neg.max measurable_const).add ((hm' en).max measurable_const)
  have hSI : Integrable (S ω) intensity := (hpi.neg.sup (integrable_zero _ _ _)).add
    (hni.sup (integrable_zero _ _ _))
  simpa only [← two_mul] using actual_comparison_source_budgets HP HN p.mesh_pos hm₁ hβ hK hK hnorm
    ha hc hSm hSI hEq ht ht₁ hθ hL

end SBM.RegularizedFiniteReplayHistory
