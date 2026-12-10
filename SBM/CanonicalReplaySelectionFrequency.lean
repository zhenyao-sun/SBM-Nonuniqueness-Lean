import SBM.CanonicalGridRetention
import SBM.RegularizedGridSamplerLaw

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionProtocolGrid
open SBM.SelectionSignLaw SBM.SelectionSignProjection

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] fieldValue TemperedPathSpace.testedValue canonicalRegularizedTent canonicalTemperedReference

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable [∀ N : ℕ, MeasurableSpace (FieldGrid (tentGridSize N))]
variable [∀ N : ℕ, BorelSpace (FieldGrid (tentGridSize N))]

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
/-- The canonical unforced weighted grid and the common uniform seeds
have their exact product law on the completed replay base. -/
theorem canonicalRegularizedGrid_hasLaw_with_uniform (N : ℕ) {η : ℝ} (hη : 0 < η) :
    let ν := uniformGrid (tentGridSize N)
    HasLaw (fun ω : AuxiliarySample gaussianNoiseMeasure ν =>
      (temperedPathTentGrid N (canonicalTemperedReference hη (auxiliaryFst ω)), auxiliarySnd ω))
      ((canonicalRegularizedGridLaw N hη).prod ν) (auxiliaryMeasure gaussianNoiseMeasure ν) := by
  let ν := uniformGrid (tentGridSize N)
  let G := temperedPathTentGrid N ∘ canonicalTemperedReference hη
  have hG : Measurable G :=
    (continuous_temperedPathTentGrid N).measurable.comp (canonicalTemperedReference_spec hη).1
  let Z := Prod.map G (id : GridUniforms (tentGridSize N) → GridUniforms (tentGridSize N))
  have hZ : Measurable Z := hG.prodMap measurable_id
  have hZm : Measurable (fun ω : AuxiliarySample gaussianNoiseMeasure ν =>
      (G (auxiliaryFst ω), auxiliarySnd ω)) :=
    (hG.comp measurePreserving_auxiliary_fst.measurable).prodMk measurePreserving_auxiliary_snd.measurable
  refine ⟨hZm.aemeasurable, ?_⟩
  change Measure.map (fun ω : AuxiliarySample gaussianNoiseMeasure ν =>
    (G (auxiliaryFst ω), auxiliarySnd ω)) (auxiliaryMeasure gaussianNoiseMeasure ν) =
    (Measure.map G gaussianNoiseMeasure).prod ν
  have hProd : (Measure.map G gaussianNoiseMeasure).prod ν =
      Measure.map Z (gaussianNoiseMeasure.prod ν) := by
    simpa only [Measure.map_id] using Measure.map_prod_map gaussianNoiseMeasure ν hG
      (measurable_id (α := GridUniforms (tentGridSize N)))
  rw [hProd]
  ext A hA
  rw [Measure.map_apply hZm hA, Measure.map_apply hZ hA]
  exact Measure.completion_apply _ _

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
  [∀ (N : ℕ), MeasurableSpace (FieldGrid (tentGridSize N))]
  [∀ (N : ℕ), BorelSpace (FieldGrid (tentGridSize N))] in
private theorem ae_canonicalRegularizedGrid_row (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂gaussianNoiseMeasure, ∀ j : Fin (tentGridSize N), ∀ᵐ x,
      max (canonicalRegularizedTent hη ω (tentGridTime N j) x) 0 =
        fieldValue (temperedPathTentGrid N (canonicalTemperedReference hη ω) j) x := by
  obtain ⟨hU, hP⟩ := canonicalTemperedReference_spec hη
  obtain ⟨hu, _, _, _, _⟩ := canonicalRegularizedTent_spec hη
  have hField (t : ℝ) : Measurable (fun z : GaussianNoiseSample × ℝ =>
      canonicalRegularizedTent hη z.1 t z.2) :=
    (hu.mono gaussianNoiseBasis.predictable_le le_rfl).comp
      (measurable_fst.prodMk ((measurable_const (a := t)).prodMk measurable_snd))
  refine ae_all_iff.mpr fun j => ?_
  let t := tentGridTime N j
  let U := canonicalTemperedReference hη
  have ht : 0 < t := tentGridTime_pos N j
  have hEval : Measurable (fun z : GaussianNoiseSample × ℝ => (U z.1).testedValue t z.2) :=
    TemperedPathSpace.continuous_testedValue.measurable.comp
      ((hU.comp measurable_fst).prodMk ((measurable_const (a := t)).prodMk measurable_snd))
  have hSet : MeasurableSet {z : GaussianNoiseSample × ℝ |
      (U z.1).testedValue t z.2 = canonicalRegularizedTent hη z.1 t z.2} :=
    measurableSet_eq_fun hEval (hField t)
  have hAe : ∀ᵐ ω ∂gaussianNoiseMeasure, ∀ᵐ x : ℝ,
      (U ω).testedValue t x = canonicalRegularizedTent hη ω t x := by
    rw [Measure.ae_ae_comm hSet]
    exact ae_of_all _ fun x => (hP t ht.le x).trans (Eventually.of_forall fun ω => if_pos ht)
  filter_upwards [hAe] with ω hω
  exact hω.mono fun x hx => by
    unfold fieldValue temperedPathTentGrid
    rw [TemperedPathSpace.profileAt_apply, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
    rw [show (proposalTimes (tentGridSize N)
      (m := dyadicRadius N) (Real.rpow_nonneg (by norm_num) _) j : ℝ) = t from rfl, hx]

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
  [∀ (N : ℕ), MeasurableSpace (FieldGrid (tentGridSize N))]
  [∀ (N : ℕ), BorelSpace (FieldGrid (tentGridSize N))] in
/-- The canonical reference policy at a genuine source slot has exactly
the same occurrence event and center as the finite-grid sampler. -/
theorem canonicalRegularizedProposal_ae_gridSelection
    {η : ℝ} (hη : 0 < η) (N : ℕ)
    (p : ProposalParameters) (hMesh : p.mesh = dyadicRadius N) (β K : ℝ)
    (i : Fin (tentGridSize N)) :
    let n := tentGridSize N
    let ν := uniformGrid n
    let F := gaussianNoiseBasis.withAuxiliary ν
    let schedule := RegularizedProposalSchedule.dyadic N
    let u := canonicalRegularizedTent hη ∘ (auxiliaryFst : AuxiliarySample gaussianNoiseMeasure ν → _)
    ∃ hu : Measurable[F.predictable] (fun z : AuxiliarySample gaussianNoiseMeasure ν × SpaceTime =>
      u z.1 z.2.1 z.2.2),
    let uniform (j : ℕ) := gridUniformAt (n := n) j ∘
      (auxiliarySnd : AuxiliarySample gaussianNoiseMeasure ν → GridUniforms n)
    let hUniform (j : ℕ) := (measurable_gridUniformAt (n := n) j).comp
      (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
    let Z (ω : AuxiliarySample gaussianNoiseMeasure ν) :=
      (temperedPathTentGrid N (canonicalTemperedReference hη (auxiliaryFst ω)), auxiliarySnd ω)
    let G := screenedKernel p.depth p.mesh_pos p.gaussianWeight_pos p.strength_pos
      p.lowerScreen p.upperScreen p.exponent
    ∀ᵐ ω ∂auxiliaryMeasure gaussianNoiseMeasure ν,
      (ω ∈ (p.regularizedProposal schedule β K n u hu uniform hUniform (schedule.slot i)).selected ↔
        Z ω ∈ sampledSelection G p.mesh β K i) ∧
      (p.regularizedProposal schedule β K n u hu uniform hUniform (schedule.slot i)).center ω =
        gridCenter G i (Z ω) := by
  intro n ν F schedule u
  obtain ⟨hu₀, hTent, hMom, hMild, _⟩ := canonicalRegularizedTent_spec hη
  obtain ⟨hu, _, _, _⟩ := canonicalWhiteNoise.regularized_tent_withAuxiliary (ν := ν)
    (canonicalRegularizedTent hη) hu₀ hTent hMom hMild
  refine ⟨hu, ?_⟩
  intro uniform hUniform Z G
  rw [p.regularizedProposal_at_candidate schedule β K n i i.isLt u hu uniform hUniform]
  apply p.regularizedCandidate_ae_gridSelection schedule.slot schedule.strictMono_slot.monotone β K i
    u hu uniform hUniform Z
  have h := (measurePreserving_auxiliary_fst (P := gaussianNoiseMeasure) (ν := ν)).quasiMeasurePreserving.ae
    (ae_canonicalRegularizedGrid_row N hη)
  filter_upwards [h] with ω hω
  intro j
  have hSlot : schedule.slot j ≠ 0 := by
    change 2 ^ N + 4 * j.val ≠ 0
    positivity
  have hTime : sourceGridClock p.mesh (schedule.slot j) = tentGridTime N j := by
    rw [hMesh, RegularizedProposalSchedule.dyadic_clock]
    rfl
  refine ⟨?_, ?_⟩
  · simpa only [regularizedProposalRow, if_neg hSlot, hTime] using hω j
  · exact dif_pos j.isLt

/-- The expected grid mass is exactly the mesh times the sum of
canonical reference selection probabilities on the replay base. -/
theorem exists_canonicalReference_selection_frequency
    {η : ℝ} (hη : 0 < η) (N : ℕ) (p : ProposalParameters) (hMesh : p.mesh = dyadicRadius N)
    (β K : ℝ) :
    let n := tentGridSize N
    let ν := uniformGrid n
    let F := gaussianNoiseBasis.withAuxiliary ν
    let schedule := RegularizedProposalSchedule.dyadic N
    let u := canonicalRegularizedTent hη ∘ (auxiliaryFst : AuxiliarySample gaussianNoiseMeasure ν → _)
    ∃ hu : Measurable[F.predictable] (fun z : AuxiliarySample gaussianNoiseMeasure ν × SpaceTime =>
      u z.1 z.2.1 z.2.2),
    let uniform (j : ℕ) := gridUniformAt (n := n) j ∘
      (auxiliarySnd : AuxiliarySample gaussianNoiseMeasure ν → GridUniforms n)
    let hUniform (j : ℕ) := (measurable_gridUniformAt (n := n) j).comp
      (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
    let G := screenedKernel p.depth p.mesh_pos p.gaussianWeight_pos p.strength_pos
      p.lowerScreen p.upperScreen p.exponent
    (∫ z, gridMass p.mesh (gridAccepted (sampledProposal G n) (sampledLocation G n) n p.mesh β K z)
      ∂(canonicalRegularizedGridLaw N hη).prod ν) =
      p.mesh * ∑ i : Fin n, (auxiliaryMeasure gaussianNoiseMeasure ν).real
        (p.regularizedProposal schedule β K n u hu uniform hUniform (schedule.slot i)).selected := by
  intro n ν F schedule u
  obtain ⟨hu₀, hTent, hMom, hMild, _⟩ := canonicalRegularizedTent_spec hη
  obtain ⟨hu, _, _, _⟩ := canonicalWhiteNoise.regularized_tent_withAuxiliary (ν := ν)
    (canonicalRegularizedTent hη) hu₀ hTent hMom hMild
  refine ⟨hu, ?_⟩
  intro uniform hUniform G
  let R := auxiliaryMeasure gaussianNoiseMeasure ν
  let Q := canonicalRegularizedGridLaw N hη
  let Z (ω : AuxiliarySample gaussianNoiseMeasure ν) :=
    (temperedPathTentGrid N (canonicalTemperedReference hη (auxiliaryFst ω)), auxiliarySnd ω)
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
    ((continuous_temperedPathTentGrid N).measurable.comp (canonicalTemperedReference_spec hη).1).aemeasurable
  have hLaw : HasLaw Z (Q.prod ν) R := canonicalRegularizedGrid_hasLaw_with_uniform N hη
  refine (sampled_frequency_of_law hLaw G p.mesh β K).trans (congrArg (p.mesh * ·) ?_)
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hu', h⟩ := canonicalRegularizedProposal_ae_gridSelection hη N p hMesh β K i
  rw [measureReal_def, measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [h] with ω hω
  exact propext hω.1.symm

set_option maxHeartbeats 1700000 in
/-- The actual chronological replay history inherits the positive
candidate-selection frequency from the canonical reference grid. -/
theorem exists_tentDyadicReplay_with_selection_frequency
    {η D radius Rw : ℝ} (hη : 0 < η) (hD : 0 < D)
    (p : ProposalParameters) (β K : ℝ) (N : ℕ) (hMesh : p.mesh = dyadicRadius N)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hw : LipschitzWith Lw w) (hR : 0 ≤ radius)
    (hw₀ : ∀ y, radius < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) {margin : ℝ}
    (hRetained :
      let n := tentGridSize N
      let G := screenedKernel p.depth p.mesh_pos p.gaussianWeight_pos p.strength_pos
        p.lowerScreen p.upperScreen p.exponent
      margin ≤ ∫ z, gridMass p.mesh
          (gridAccepted (sampledProposal G n) (sampledLocation G n) n p.mesh β K z)
        ∂(canonicalRegularizedGridLaw N hη).prod (uniformGrid n)) :
    let n := tentGridSize N
    let schedule := RegularizedProposalSchedule.dyadic N
    let slots := schedule.slot n
    let ν := uniformGrid n
    let F₀ := gaussianNoiseBasis.withAuxiliary ν
    let W₀ := canonicalWhiteNoise.withAuxiliary ν
    let F₁ := F₀.withAuxiliary (replayPairSeedLaw slots)
    let W₁ := W₀.withAuxiliary (replayPairSeedLaw slots)
    let Ω := AuxiliarySample gaussianNoiseMeasure ν
    let uniform (j : ℕ) := gridUniformAt (n := n) j ∘ (auxiliarySnd : Ω → GridUniforms n)
    let hUniform (j : ℕ) := (measurable_gridUniformAt (n := n) j).comp
      (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
    let policy (i : ℕ) (V : RegularizedReplayState W₀ η (BoundedPredictableField.tentHeat F₀)) :=
      p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform i
    let P₀ := auxiliaryMeasure gaussianNoiseMeasure ν
    ∃ (U : Signs slots → RegularizedReplayState W₀ η (BoundedPredictableField.tentHeat F₀))
      (X Y : RegularizedReplayState W₁ η (BoundedPredictableField.tentHeat F₁))
      (history : RegularizedFiniteReplayHistory W₀ η p.mesh D 1 p.mesh_pos
        (BoundedPredictableField.tentHeat F₀) w slots hw.continuous.measurable hunit policy U),
      (∀ z t x, 0 < t → X.field z t x = (U (auxiliarySnd z).1).field (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → Y.field z t x = (U (auxiliarySnd z).2).field (auxiliaryFst z) t x) ∧
      margin ≤ p.mesh * ∑ i : Fin slots, ((fairSigns slots).prod P₀).real
        {a | a.2 ∈ (policy i (history.state a.1 i)).selected} := by
  intro n schedule slots ν F₀ W₀ F₁ W₁ Ω uniform hUniform policy P₀
  obtain ⟨u, U, X, Y, ⟨hu₀, hu, history, hHistory⟩, _, _, _, _, _, hX, hY, _, _, _, _, _, _, _, _⟩ :=
    exists_tentDyadicRegularizedReplayPair hη hD p β K N hMesh hw hR hw₀ hunit hRw hwb
  subst u
  obtain ⟨hu', hFreq⟩ := exists_canonicalReference_selection_frequency hη N p hMesh β K
  refine ⟨U, X, Y, history, hX, hY, ?_⟩
  let lift (i : Fin n) : Fin slots := ⟨schedule.slot i, schedule.strictMono_slot i.isLt⟩
  let e : Fin n ↪ Fin slots :=
    ⟨lift, fun _ _ h => Fin.ext (schedule.strictMono_slot.injective (congrArg Fin.val h))⟩
  let f (i : Fin slots) := ((fairSigns slots).prod P₀).real
    {a | a.2 ∈ (policy i (history.state a.1 i)).selected}
  have hEq (i : Fin n) :
      P₀.real (p.regularizedProposal schedule β K n
        (canonicalRegularizedTent hη ∘ auxiliaryFst) hu' uniform hUniform (schedule.slot i)).selected =
        f (e i) := by
    change P₀.real _ = ((fairSigns slots).prod P₀).real
      {a | a.2 ∈ (policy (e i) (history.state a.1 (e i))).selected}
    exact congrArg ENNReal.toReal (hHistory.1 (e i)).symm
  have hSum : (∑ i : Fin n, f (e i)) ≤ ∑ i : Fin slots, f i := by
    rw [← Finset.sum_map Finset.univ e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => ENNReal.toReal_nonneg)
  calc
    margin ≤ p.mesh * ∑ i : Fin n, P₀.real (p.regularizedProposal schedule β K n
        (canonicalRegularizedTent hη ∘ auxiliaryFst) hu' uniform hUniform (schedule.slot i)).selected :=
      hRetained.trans hFreq.le
    _ = p.mesh * ∑ i : Fin n, f (e i) :=
      congrArg (p.mesh * ·) (Finset.sum_congr rfl fun i _ => hEq i)
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum p.mesh_pos.le

end SBM
