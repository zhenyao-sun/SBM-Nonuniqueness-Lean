import SBM.RegularizedReplayPullback
import SBM.ShiftedWalshFiniteSum

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical

namespace SBM

variable {Ω I : Type} [MeasurableSpace Ω] [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- Choose a field using a sign array sampled at the initial time.
The default field supplies the common initial-time convention. -/
noncomputable def initialBranchField (e₀ : I) (choice : Ω → I) (u : I → Field Ω) : Field Ω :=
  fun ω t y => u (if 0 < t then choice ω else e₀) ω t y

omit [IsProbabilityMeasure P] in
private theorem initialBranchField_predictable (e₀ : I) (choice : Ω → I)
    (hChoice : Measurable[F.filtration 0] choice) (u : I → Field Ω)
    (hu : ∀ i, Measurable[F.predictable] (fun z : Ω × SpaceTime => u i z.1 z.2.1 z.2.2)) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => initialBranchField e₀ choice u z.1 z.2.1 z.2.2) := by
  classical
  let A (i : I) := choice ⁻¹' {i}
  let S := futureEvent (univ : Set Ω) 0
  let Ipart (i : I) := (futureEvent (A i) 0).indicator (fun z : Ω × SpaceTime => u i z.1 z.2.1 z.2.2)
  have hPart (i : I) : Measurable[F.predictable] (Ipart i) :=
    (hu i).indicator (F.predictable_futureEvent (A i) 0 le_rfl (hChoice (measurableSet_singleton i)))
  have hRest : Measurable[F.predictable] (Sᶜ.indicator (fun z : Ω × SpaceTime => u e₀ z.1 z.2.1 z.2.2)) :=
    (hu e₀).indicator (F.predictable_futureEvent univ 0 le_rfl MeasurableSet.univ).compl
  have he (z : Ω × SpaceTime) : initialBranchField e₀ choice u z.1 z.2.1 z.2.2 =
      (∑ i, Ipart i z) + Sᶜ.indicator (fun z : Ω × SpaceTime => u e₀ z.1 z.2.1 z.2.2) z := by
    have hm : z ∈ S ↔ 0 < z.2.1 := by simp [S, futureEvent]
    by_cases h : 0 < z.2.1
    · rw [indicator_of_notMem (notMem_compl_iff.mpr (hm.mpr h)), add_zero]
      rw [Finset.sum_eq_single_of_mem (choice z.1) (Finset.mem_univ _) (fun i _ hi => by
        have hn : z ∉ futureEvent (A i) 0 := fun hz => hi hz.1.symm
        exact indicator_of_notMem hn _)]
      have hi : Ipart (choice z.1) z = u (choice z.1) z.1 z.2.1 z.2.2 :=
        indicator_of_mem (show z ∈ futureEvent (A (choice z.1)) 0 from ⟨rfl, h, mem_univ _⟩) _
      rw [hi, initialBranchField, if_pos h]
    · rw [indicator_of_mem (show z ∈ Sᶜ from fun hz => h (hm.mp hz))]
      have hh (i : I) : Ipart i z = 0 :=
        indicator_of_notMem (show z ∉ futureEvent (A i) 0 from fun hz => h hz.2.1) _
      simp [initialBranchField, h, hh]
  simp_rw [he]
  exact (Finset.measurable_sum _ fun i _ => hPart i).add hRest

set_option maxHeartbeats 950000 in
/-- A finite initial random sign choice preserves the controlled mild
identity. Both the solution and its source multiplier use the same
branch under the original common white noise. -/
theorem WhiteNoise.controlledMildAt_initialBranch (W : WhiteNoise F)
    {η t x : ℝ} (ht : 0 < t) {d : BoundedPredictableField F} (e₀ : I)
    (choice : Ω → I) (hChoice : Measurable[F.filtration 0] choice) (b u : I → Field Ω)
    (h : ∀ i, ControlledMildAt W η d (b i) (u i) t x) :
    ControlledMildAt W η d (initialBranchField e₀ choice b) (initialBranchField e₀ choice u) t x := by
  classical
  choose g hg hM using h
  let A (i : I) := choice ⁻¹' {i}
  have hA (i : I) : MeasurableSet[F.filtration 0] (A i) := hChoice (measurableSet_singleton i)
  let k (i : I) := (g i).restrict (futureEvent (A i) 0) (F.predictable_futureEvent _ _ le_rfl (hA i))
  let G := PredictableL2.finsetLinear Finset.univ (fun _ => 1) k
  have hG : G.val = regularizedConvolutionIntegrand η (initialBranchField e₀ choice u) t x := by
    funext z
    change (∑ i, (1 : ℝ) * (k i).val z) = _
    simp only [one_mul]
    by_cases hz : 0 < z.2.1
    · have hOff (i : I) (_ : i ∈ Finset.univ) (hi : i ≠ choice z.1) : (k i).val z = 0 :=
        indicator_of_notMem (show z ∉ futureEvent (A i) 0 from fun hz => hi hz.1.symm) _
      rw [Finset.sum_eq_single_of_mem (choice z.1) (Finset.mem_univ _) hOff]
      have hki : (k (choice z.1)).val z = (g (choice z.1)).val z :=
        indicator_of_mem (show z ∈ futureEvent (A (choice z.1)) 0 from ⟨rfl, hz, mem_univ _⟩) _
      rw [hki, hg]
      simp only [regularizedConvolutionIntegrand, initialBranchField, if_pos hz]
    · have hOff (i : I) (_ : i ∈ Finset.univ) : (k i).val z = 0 :=
        indicator_of_notMem (show z ∉ futureEvent (A i) 0 from fun hz' => hz hz'.2.1) _
      rw [Finset.sum_eq_zero hOff]
      simp [regularizedConvolutionIntegrand, convolutionKernel, hz]
  have hI (i : I) : (W.walshIntegral.integral (k i) : Ω → ℝ) =ᵐ[P]
      (A i).indicator (W.walshIntegral.integral (g i) : Ω → ℝ) := by
    have hI := W.integral_futureEvent (g i) (A i) 0 le_rfl (hA i)
    have hz : W.walshIntegral.integral ((g i).restrictTime 0) = 0 := by
      simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 (g i) (g i) ((g i).restrictTime 0)
        (ae_of_all _ fun z => by
          change (timeCut Ω 0).indicator (g i).val z = _
          have he : z ∉ timeCut Ω 0 := fun hz => hz.2.1.1.not_ge hz.2.1.2
          simp [indicator_of_notMem he])
    rw [hz] at hI
    filter_upwards [hI, Lp.coeFn_zero ℝ 2 P] with ω he h₀
    rw [he]
    by_cases hω : ω ∈ A i
    · rw [indicator_of_mem hω, indicator_of_mem hω, h₀]
      exact sub_zero _
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  let zero : PredictableL2 F := PredictableL2.finsetLinear (∅ : Finset I) (fun _ => 1) k
  have hz (g : PredictableL2 F) : W.shiftedWalshValue zero g = W.walshIntegral.integral g := by
    funext ω
    change W.walshIntegral.integral g ω - (∫ p, 0 * g.val (ω, p) ∂intensity) = _
    simp
  have hTot := W.shiftedWalshValue_finsetLinear zero Finset.univ (fun _ : I => 1) k G
    (ae_of_all _ fun _ => rfl)
  simp only [hz, one_mul] at hTot
  refine ⟨G, hG, ?_⟩
  filter_upwards [hTot, ae_all_iff.mpr hI, ae_all_iff.mpr hM] with ω he hi hMω
  have hWalsh : W.walshIntegral.integral G ω = W.walshIntegral.integral (g (choice ω)) ω := by
    rw [he]
    simp_rw [hi]
    rw [Finset.sum_eq_single_of_mem (choice ω) (Finset.mem_univ _) (fun i _ hne =>
      indicator_of_notMem (show ω ∉ A i from fun he' => hne he'.symm) _)]
    exact indicator_of_mem (show ω ∈ A (choice ω) from rfl) _
  have hDrift : driftConvolution (regularizedDriftSource η (initialBranchField e₀ choice b)
      (initialBranchField e₀ choice u)) ω t x =
      driftConvolution (regularizedDriftSource η (b (choice ω)) (u (choice ω))) ω t x := by
    apply integral_congr_ae
    apply ae_of_all
    intro p
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · simp only [regularizedDriftSource, initialBranchField, if_pos hp.1]
    · simp [convolutionKernel, hp]
  rw [hWalsh, hDrift]
  simpa only [initialBranchField, if_pos ht] using hMω (choice ω)

/-- Select a finite family of replay states with an initially measurable sign array. -/
noncomputable def RegularizedReplayState.initialBranch {W : WhiteNoise F} {η : ℝ}
    {d : BoundedPredictableField F} (e₀ : I) (choice : Ω → I)
    (hChoice : Measurable[F.filtration 0] choice) (U : I → RegularizedReplayState W η d) :
    RegularizedReplayState W η d := by
  classical
  refine
    { control := initialBranchField e₀ choice (fun i => (U i).control)
      field := initialBranchField e₀ choice (fun i => (U i).field)
      bound := ∑ i, (U i).bound
      bound_nonneg := Finset.sum_nonneg fun i _ => (U i).bound_nonneg
      control_bound := ?_
      control_predictable := initialBranchField_predictable e₀ choice hChoice _
        (fun i => (U i).control_predictable)
      field_predictable := initialBranchField_predictable e₀ choice hChoice _
        (fun i => (U i).field_predictable)
      moments := ?_
      mild := fun t ht x => W.controlledMildAt_initialBranch ht e₀ choice hChoice _ _
        (fun i => (U i).mild t ht x) }
  · intro ω t x
    let i := if 0 < t then choice ω else e₀
    exact ((U i).control_bound ω t x).trans
      (Finset.single_le_sum (f := fun j => (U j).bound) (fun j _ => (U j).bound_nonneg) (Finset.mem_univ i))
  · intro T
    choose M hM hU using fun i => (U i).moments T
    refine ⟨∑ i, M i, Finset.sum_nonneg (fun i _ => hM i), ?_⟩
    intro p hp
    let G (ω : Ω) := ∑ i, (U i).field ω p.1 p.2 ^ 2
    have hG : Integrable G P := integrable_finset_sum _ fun i _ => (hU i p hp).1
    have hV : Measurable (fun ω => initialBranchField e₀ choice (fun i => (U i).field) ω p.1 p.2 ^ 2) := by
      have h := (initialBranchField_predictable e₀ choice hChoice _
        (fun i => (U i).field_predictable)).mono F.predictable_le le_rfl
      exact (h.comp (measurable_id.prodMk (measurable_const (a := p)))).pow_const 2
    have hle (ω : Ω) : initialBranchField e₀ choice (fun i => (U i).field) ω p.1 p.2 ^ 2 ≤ G ω := by
      let i := if 0 < p.1 then choice ω else e₀
      exact Finset.single_le_sum (f := fun j => (U j).field ω p.1 p.2 ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hInt : Integrable _ P := hG.mono' hV.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle ω)
    refine ⟨hInt, (integral_mono hInt hG hle).trans ?_⟩
    unfold G
    rw [integral_finset_sum _ (fun i _ => (hU i p hp).1)]
    exact Finset.sum_le_sum fun i _ => (hU i p hp).2

end SBM
