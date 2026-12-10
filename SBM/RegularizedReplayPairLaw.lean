import SBM.RegularizedCanonicalExperiment
import SBM.RegularizedReplayPair
import SBM.AuxiliaryRegularized
import SBM.RegularizedMoments
import SBM.SelectionTentGridRetainedLaw
import SBM.RegularizedTwelfthMoments
import SBM.WalshPredictableTwelfthDensity
import SBM.RegularizedReplayContinuousLaw
import SBM.RegularizedReplayTemperedBounds
import SBM.TemperedPathBorel
import SBM.TemperedTwelfthCoordinateVersions

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open SBM.SelectionSampler SBM.SelectionSignLaw SBM.SelectionSignProjection

namespace SBM

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ}
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- Finite-dimensional agreement at positive times gives exact
one-point agreement of the field laws. -/
theorem map_field_eval_eq_of_positive_observation_law {v : Field Ω} {u : Field Ξ}
    (hv : ∀ p : SpaceTime, Measurable (fun ω => v ω p.1 p.2))
    (hu : ∀ p : SpaceTime, Measurable (fun ξ => u ξ p.1 p.2))
    (he : ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
      P.map (fun ω i => v ω (site i).1 (site i).2) = Q.map (fun ξ i => u ξ (site i).1 (site i).2))
    (p : SpaceTime) (hp : 0 < p.1) : P.map (fun ω => v ω p.1 p.2) = Q.map (fun ξ => u ξ p.1 p.2) := by
  have hEval : Measurable (fun a : Fin 1 → ℝ => a 0) := measurable_pi_apply 0
  have hmV : Measurable (fun ω (_ : Fin 1) => v ω p.1 p.2) := measurable_pi_lambda _ (fun _ => hv p)
  have hmU : Measurable (fun ξ (_ : Fin 1) => u ξ p.1 p.2) := measurable_pi_lambda _ (fun _ => hu p)
  rw [show (fun ω => v ω p.1 p.2) = (fun a : Fin 1 → ℝ => a 0) ∘ (fun ω _ => v ω p.1 p.2) from rfl,
    show (fun ξ => u ξ p.1 p.2) = (fun a : Fin 1 → ℝ => a 0) ∘ (fun ξ _ => u ξ p.1 p.2) from rfl,
    ← Measure.map_map hEval hmV, ← Measure.map_map hEval hmU, he 1 (fun _ => p) (fun _ => hp)]

omit [IsProbabilityMeasure P] in
private theorem integral_sq_of_eq_field_eval_law {v : Ω → ℝ} {u : Ξ → ℝ}
    (hv : Measurable v) (hu : Measurable u) (he : P.map v = Q.map u) :
    (∫ ω, v ω ^ 2 ∂P) = ∫ ξ, u ξ ^ 2 ∂Q := by
  rw [← integral_map hv.aemeasurable (f := fun z : ℝ => z ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable,
    he, integral_map hu.aemeasurable (f := fun z : ℝ => z ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable]

set_option maxHeartbeats 750000 in
/-- Form both same-noise copies and transfer every positive-time
finite-dimensional marginal of the fixed-sign replay. -/
theorem WhiteNoise.exists_regularizedReplayPair_of_observationLaw (W : WhiteNoise F)
    {η : ℝ} {d : BoundedPredictableField F} (n : ℕ) (U : Signs n → RegularizedReplayState W η d)
    (d' : BoundedPredictableField (F.withAuxiliary (replayPairSeedLaw n)))
    (hd : d'.val = d.val ∘ auxiliaryFst) (u : Field Ξ)
    (hlaw : ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
      ((fairSigns n).prod P).map (fun a i => (U a.1).field a.2 (site i).1 (site i).2) =
        Q.map (fun ξ i => u ξ (site i).1 (site i).2)) :
    ∃ L R : RegularizedReplayState (W.withAuxiliary (replayPairSeedLaw n)) η d',
      (∀ z t x, 0 < t → L.field z t x = (U (auxiliarySnd z).1).field (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → R.field z t x = (U (auxiliarySnd z).2).field (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → L.control z t x = (U (auxiliarySnd z).1).control (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → R.control z t x = (U (auxiliarySnd z).2).control (auxiliaryFst z) t x) ∧
      ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
        (auxiliaryMeasure P (replayPairSeedLaw n)).map (fun z i => L.field z (site i).1 (site i).2) =
          Q.map (fun ξ i => u ξ (site i).1 (site i).2) ∧
        (auxiliaryMeasure P (replayPairSeedLaw n)).map (fun z i => R.field z (site i).1 (site i).2) =
          Q.map (fun ξ i => u ξ (site i).1 (site i).2) := by
  obtain ⟨L, R, hL, hR, hLc, hRc⟩ := W.exists_regularizedReplayPair n U d' hd
  refine ⟨L, R, hL, hR, hLc, hRc, ?_⟩
  intro k site ht
  let A := AuxiliarySample P (replayPairSeedLaw n)
  let zL (z : A) := ((auxiliarySnd z).1, auxiliaryFst z)
  let zR (z : A) := ((auxiliarySnd z).2, auxiliaryFst z)
  let obs (a : Signs n × Ω) (i : Fin k) := (U a.1).field a.2 (site i).1 (site i).2
  have hObs : Measurable obs := by
    apply measurable_from_prod_countable_right
    intro e
    exact measurable_pi_lambda _ fun i => ((U e).field_predictable.mono F.predictable_le le_rfl).comp
      (measurable_id.prodMk (measurable_const (a := site i)))
  have hZL : Measurable zL :=
    (measurable_fst.comp measurePreserving_auxiliary_snd.measurable).prodMk
      measurePreserving_auxiliary_fst.measurable
  have hZR : Measurable zR :=
    (measurable_snd.comp measurePreserving_auxiliary_snd.measurable).prodMk
      measurePreserving_auxiliary_fst.measurable
  constructor
  · have h := funext fun z => funext fun i => hL z (site i).1 (site i).2 (ht i)
    change (fun z i => L.field z (site i).1 (site i).2) = obs ∘ zL at h
    rw [h, ← Measure.map_map hObs hZL, (replayPair_base_sign_laws (P := P) n).1]
    exact hlaw k site ht
  · have h := funext fun z => funext fun i => hR z (site i).1 (site i).2 (ht i)
    change (fun z i => R.field z (site i).1 (site i).2) = obs ∘ zR at h
    rw [h, ← Measure.map_map hObs hZR, (replayPair_base_sign_laws (P := P) n).2]
    exact hlaw k site ht

/-- Read the indexed uniform seed, with a fixed value beyond the grid. -/
noncomputable def gridUniformAt {n : ℕ} (j : ℕ) (a : GridUniforms n) : ℝ :=
  if hj : j < n then a ⟨j, hj⟩ else 0

theorem measurable_gridUniformAt {n : ℕ} (j : ℕ) :
    Measurable (fun a : GridUniforms n => gridUniformAt j a) := by
  by_cases hj : j < n
  · have he : Measurable (fun a : GridUniforms n => a ⟨j, hj⟩) := measurable_pi_apply _
    simpa only [gridUniformAt, dif_pos hj] using he
  · have he : (fun a : GridUniforms n => gridUniformAt j a) = fun _ => (0 : ℝ) :=
      funext fun a => dif_neg hj
    rw [he]
    exact measurable_const

/-- The reference tent field is fixed by the regularization parameter
before any proposal rule or sign replay is chosen. -/
noncomputable def canonicalRegularizedTent {η : ℝ} (hη : 0 < η) : Field GaussianNoiseSample :=
  (canonicalWhiteNoise.exists_global_regularized_tent_twelfth hη
    (fun g hg => (canonicalWhiteNoise.walshIntegral_memLp_twelve_of_mixed g hg).2)).choose

theorem canonicalRegularizedTent_spec {η : ℝ} (hη : 0 < η) :
    let u := canonicalRegularizedTent hη
    Measurable[gaussianNoiseBasis.predictable]
      (fun z : GaussianNoiseSample × SpaceTime => u z.1 z.2.1 z.2.2) ∧
    (∀ ω x, u ω 0 x = tent x) ∧
    (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) gaussianNoiseMeasure ∧
        (∫ ω, u ω p.1 p.2 ^ 2 ∂gaussianNoiseMeasure) ≤ M) ∧
    (∀ t > 0, ∀ x, ∃ g : PredictableL2 gaussianNoiseBasis,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂gaussianNoiseMeasure, u ω t x =
        heatFlow tent t x + canonicalWhiteNoise.walshIntegral.integral g ω) ∧
    ∀ p : SpaceTime, MemLp (fun ω => u ω p.1 p.2) 12 gaussianNoiseMeasure ∧
      eLpNorm (fun ω => u ω p.1 p.2) 12 gaussianNoiseMeasure ≤
        ENNReal.ofReal (regularizedTwelfthMomentBound p.1) :=
  (canonicalWhiteNoise.exists_global_regularized_tent_twelfth hη
    (fun g hg => (canonicalWhiteNoise.walshIntegral_memLp_twelve_of_mixed g hg).2)).choose_spec

set_option maxHeartbeats 900000 in
/-- Instantiate the archived finite tent experiment with actual
independent uniform proposals and two independent sign arrays on a
common white noise. Both controlled fields have the unforced
regularized tent law on every finite family of positive-time sites. -/
theorem exists_tentDyadicRegularizedReplayPair {η D radius Rw : ℝ}
    (hη : 0 < η) (hD : 0 < D) (p : ProposalParameters) (β K : ℝ) (N : ℕ)
    (hMesh : p.mesh = SelectionPacking.dyadicRadius N)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hw : LipschitzWith Lw w) (hR : 0 ≤ radius)
    (hw₀ : ∀ y, radius < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) :
    let n := tentGridSize N
    let schedule := RegularizedProposalSchedule.dyadic N
    let slots := schedule.slot n
    let ν := uniformGrid n
    let F₀ := gaussianNoiseBasis.withAuxiliary ν
    let W₀ := canonicalWhiteNoise.withAuxiliary ν
    let F₁ := F₀.withAuxiliary (replayPairSeedLaw slots)
    let W₁ := W₀.withAuxiliary (replayPairSeedLaw slots)
    let uniform (j : ℕ) := (gridUniformAt (n := n) j) ∘
      (auxiliarySnd : AuxiliarySample gaussianNoiseMeasure ν → GridUniforms n)
    let hUniform (j : ℕ) := (measurable_gridUniformAt (n := n) j).comp
      (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
    let policy (i : ℕ) (V : RegularizedReplayState W₀ η (BoundedPredictableField.tentHeat F₀)) :=
      p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform i
    let d := BoundedPredictableField.tentHeat F₁
    let P₁ := auxiliaryMeasure (auxiliaryMeasure gaussianNoiseMeasure ν) (replayPairSeedLaw slots)
    ∃ (u : Field _) (U : Signs slots → RegularizedReplayState W₀ η (BoundedPredictableField.tentHeat F₀))
      (L R : RegularizedReplayState W₁ η d),
      (u = canonicalRegularizedTent hη ∧ ∃ hu' : Measurable[F₀.predictable]
          (fun z : AuxiliarySample gaussianNoiseMeasure ν × SpaceTime => u (auxiliaryFst z.1) z.2.1 z.2.2),
        ∃ history : RegularizedFiniteReplayHistory W₀ η p.mesh D 1 p.mesh_pos
            (BoundedPredictableField.tentHeat F₀) w slots hw.continuous.measurable hunit policy U,
          (∀ i : Fin slots,
            ((fairSigns slots).prod (auxiliaryMeasure gaussianNoiseMeasure ν))
                {a | a.2 ∈ (policy i (history.state a.1 i)).selected} =
              (auxiliaryMeasure gaussianNoiseMeasure ν)
                (p.regularizedProposal schedule β K n (u ∘ auxiliaryFst) hu' uniform hUniform i).selected) ∧
          Nonempty (RegularizedCanonicalSlotAlignment W₀ (auxiliaryMeasure gaussianNoiseMeasure ν)
            η p.mesh D (u ∘ auxiliaryFst) w slots
            (fun i => (p.regularizedProposal schedule β K n (u ∘ auxiliaryFst) hu' uniform hUniform i).selected)
            (fun i => (p.regularizedProposal schedule β K n (u ∘ auxiliaryFst) hu' uniform hUniform i).center)
            (fun e i => (policy i (history.state e i)).selected)
            (fun e i => (policy i (history.state e i)).center)
            (fun e => (U e).field) (fun e => (U e).control))) ∧
      (∀ j, sourceGridClock p.mesh (schedule.slot j) = SelectionPacking.gridTime p.mesh j) ∧
      Measurable[gaussianNoiseBasis.predictable] (fun z : _ × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω x, u ω 0 x = tent x) ∧
      (∀ t > 0, ∀ x, ∃ g : PredictableL2 gaussianNoiseBasis,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂gaussianNoiseMeasure, u ω t x = heatFlow tent t x + canonicalWhiteNoise.walshIntegral.integral g ω) ∧
      (∀ e e' i, i ≤ slots → (∀ j : Fin slots, j.val < i → e j = e' j) →
        ∀ t > 0, t ≤ sourceGridClock p.mesh i → ∀ x,
          ∀ᵐ a ∂auxiliaryMeasure gaussianNoiseMeasure ν, (U e).field a t x = (U e').field a t x) ∧
      (∀ z t x, 0 < t → L.field z t x = (U (auxiliarySnd z).1).field (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → R.field z t x = (U (auxiliarySnd z).2).field (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → (t, x) ∉ Ioc 0 (sourceGridClock p.mesh slots) ×ˢ
          Icc (-(1 + Real.sqrt p.mesh * radius)) (1 + Real.sqrt p.mesh * radius) →
        L.control z t x = 0 ∧ R.control z t x = 0) ∧
      (∀ (T : ℝ) {t : ℝ}, t ∈ Ioc 0 T → ∀ x,
        (∫ z, L.field z t x ^ 2 ∂P₁) ≤ (1 + Real.sqrt T / Real.sqrt Real.pi) ^ 2 ∧
          (∫ z, R.field z t x ^ 2 ∂P₁) ≤ (1 + Real.sqrt T / Real.sqrt Real.pi) ^ 2) ∧
      (∀ t > 0, ∀ x, ∀ V : RegularizedReplayState W₁ η d, V = L ∨ V = R →
        MemLp (fun z => V.field z t x) 12 P₁ ∧
          eLpNorm (fun z => V.field z t x) 12 P₁ ≤ ENNReal.ofReal (regularizedTwelfthMomentBound t)) ∧
      (∀ V : RegularizedReplayState W₁ η d, V = L ∨ V = R →
        ∃ Y : (ℝ × ℝ) → _ → ℝ, (∀ z : ℝ × ℝ, 0 ≤ z.1 → Measurable (Y z)) ∧
          (∀ a, ContinuousOn (fun z => Y z a) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
          ∀ z : ℝ × ℝ, 0 ≤ z.1 → Y z =ᵐ[P₁] fun a => regularizedTentConvolutionPart V.field a z.1 z.2) ∧
      (∀ V : RegularizedReplayState W₁ η d, V = L ∨ V = R → ∀ T ≥ (0 : ℝ),
        let C := (44 * regularizedTwelfthMomentBound T / Real.sqrt Real.pi) * (1 + Real.sqrt T)
        let X (z : SpaceTime) (a : _) := regularizedTentConvolutionPart V.field a z.1 z.2
        0 ≤ C ∧
        (∀ z : SpaceTime, z.1 ∈ Icc 0 T → eLpNorm (X z) 12 P₁ ^ 2 ≤ ENNReal.ofReal C) ∧
        ∀ z w : SpaceTime, z.1 ∈ Icc 0 T → w.1 ∈ Icc 0 T →
          eLpNorm (fun a => X z a - X w a) 12 P₁ ^ 2 ≤
            ENNReal.ofReal (C * (|z.2 - w.2| + Real.sqrt |z.1 - w.1|))) ∧
      (∀ V : RegularizedReplayState W₁ η d, V = L ∨ V = R →
        ∃ Z : _ → TemperedPathSpace, Measurable Z ∧
          ∀ z : TemperedSurfaceDomain,
            (fun a => (Z a).eval z) =ᵐ[P₁] fun a => regularizedTentConvolutionPart V.field a z.1 z.2) ∧
      (∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
        P₁.map (fun z i => L.field z (site i).1 (site i).2) =
          gaussianNoiseMeasure.map (fun ω i => u ω (site i).1 (site i).2) ∧
        P₁.map (fun z i => R.field z (site i).1 (site i).2) =
          gaussianNoiseMeasure.map (fun ω i => u ω (site i).1 (site i).2)) ∧
      ((∀ x, 0 ≤ w x) → ∀ (φ : ℝ → ℝ), Measurable φ → ∀ B ≥ 0, (∀ x, |φ x| ≤ B) →
        ∀ t ≥ 0,
        let primitive (V : RegularizedReplayState W₁ η d) (z : _) :=
          ∫ r in 0..t, ∫ x, φ x * regularizedDriftSource η V.control V.field z r x
        (MemLp (primitive L) 2 P₁ ∧ (∫ z, primitive L z ^ 2 ∂P₁) ≤ 2 * (t + p.mesh) * B ^ 2 * p.mesh) ∧
        (MemLp (primitive R) 2 P₁ ∧ (∫ z, primitive R z ^ 2 ∂P₁) ≤ 2 * (t + p.mesh) * B ^ 2 * p.mesh)) := by
  intro n schedule slots ν F₀ W₀ F₁ W₁ uniform hUniform policy d P₁
  let u := canonicalRegularizedTent hη
  obtain ⟨hu, hzero, hMom, hMild, hTwelfth⟩ := canonicalRegularizedTent_spec hη
  obtain ⟨hv, _, hMom', hMild'⟩ := canonicalWhiteNoise.regularized_tent_withAuxiliary (ν := ν)
    u hu hzero hMom hMild
  have hSeed : HasLaw (auxiliarySnd : AuxiliarySample gaussianNoiseMeasure ν → _) ν
      (auxiliaryMeasure gaussianNoiseMeasure ν) :=
    ⟨measurePreserving_auxiliary_snd.measurable.aemeasurable, measurePreserving_auxiliary_snd.map_eq⟩
  obtain ⟨U, hHistory, hSupp, hCausal, hLaw, hCenteredSlots⟩ := W₀.exists_canonicalRegularizedReplay hη hD p schedule β K n slots
    hw hR hw₀ hunit hRw hwb (u ∘ auxiliaryFst) hv
    (fun T => let ⟨M, _, hM⟩ := hMom' T; ⟨M, hM⟩) hMild'
    (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν)) hSeed (gridUniformAt (n := n)) (measurable_gridUniformAt (n := n))
  have hMarg (k : ℕ) (site : Fin k → SpaceTime) (ht : ∀ i, 0 < (site i).1) := hLaw k site ht
  obtain ⟨L, R, hL, hR', hLc, hRc, hPair⟩ := W₀.exists_regularizedReplayPair_of_observationLaw slots U d rfl
    (Q := gaussianNoiseMeasure) u (fun k site ht => by
      have hObs : Measurable (fun ω i => u ω (site i).1 (site i).2) :=
        measurable_pi_lambda _ fun i => (hu.mono gaussianNoiseBasis.predictable_le le_rfl).comp
          (measurable_id.prodMk (measurable_const (a := site i)))
      rw [hMarg k site ht]
      change (auxiliaryMeasure gaussianNoiseMeasure ν).map
        ((fun ω i => u ω (site i).1 (site i).2) ∘ auxiliaryFst) = _
      rw [← Measure.map_map hObs measurePreserving_auxiliary_fst.measurable,
        measurePreserving_auxiliary_fst.map_eq])
  have hEvalRef (p : SpaceTime) : Measurable (fun ω => u ω p.1 p.2) :=
    (hu.mono gaussianNoiseBasis.predictable_le le_rfl).comp
      (measurable_id.prodMk (measurable_const (a := p)))
  have hEvalCopy (V : RegularizedReplayState W₁ η d) (p : SpaceTime) :
      Measurable (fun z => V.field z p.1 p.2) :=
    (V.field_predictable.mono F₁.predictable_le le_rfl).comp
      (measurable_id.prodMk (measurable_const (a := p)))
  have hCopyLaw (V : RegularizedReplayState W₁ η d) (hV : V = L ∨ V = R) :
      ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
        P₁.map (fun z i => V.field z (site i).1 (site i).2) =
          gaussianNoiseMeasure.map (fun ω i => u ω (site i).1 (site i).2) := by
    rcases hV with rfl | rfl
    · exact fun k site hs => (hPair k site hs).1
    · exact fun k site hs => (hPair k site hs).2
  refine ⟨u, U, L, R, ⟨rfl, hv, hHistory⟩, (fun j => by rw [hMesh]; exact RegularizedProposalSchedule.dyadic_clock N j),
    hu, hzero, hMild, hCausal, hL, hR', ?_, ?_, ?_, ?_, ?_, ?_, hPair, ?_⟩
  · intro z t x ht hp
    exact ⟨(hLc z t x ht).trans (hSupp _ _ _ _ hp), (hRc z t x ht).trans (hSupp _ _ _ _ hp)⟩
  · intro T t ht x
    obtain ⟨_, _, hM⟩ := hMom T
    have hBound := canonicalWhiteNoise.integral_sq_regularized_tent_le hη.le u hu hzero
      (ht.1.le.trans ht.2) (fun p hp => hM p hp.2) (fun s hs y => hMild s hs.1 y) t ⟨ht.1.le, ht.2⟩ x
    have hPairBound (V : RegularizedReplayState W₁ η d)
        (hV : ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
          P₁.map (fun z i => V.field z (site i).1 (site i).2) =
            gaussianNoiseMeasure.map (fun ω i => u ω (site i).1 (site i).2)) :
        (∫ z, V.field z t x ^ 2 ∂P₁) ≤ (1 + Real.sqrt T / Real.sqrt Real.pi) ^ 2 := by
      exact (integral_sq_of_eq_field_eval_law (hEvalCopy V (t, x)) (hEvalRef (t, x))
        (map_field_eval_eq_of_positive_observation_law (hEvalCopy V) hEvalRef hV (t, x) ht.1)).le.trans hBound
    exact ⟨hPairBound L (fun k site hs => (hPair k site hs).1), hPairBound R (fun k site hs => (hPair k site hs).2)⟩
  · intro t ht x V hVR
    have he := map_field_eval_eq_of_positive_observation_law (hEvalCopy V) hEvalRef (hCopyLaw V hVR) (t, x) ht
    have hi : eLpNorm (fun z => V.field z t x) 12 P₁ =
        eLpNorm (fun ω => u ω t x) 12 gaussianNoiseMeasure := by
      calc
        _ = eLpNorm (id : ℝ → ℝ) 12 (P₁.map (fun z => V.field z t x)) :=
          (eLpNorm_map_measure measurable_id.aestronglyMeasurable (hEvalCopy V (t, x)).aemeasurable).symm
        _ = eLpNorm (id : ℝ → ℝ) 12 (gaussianNoiseMeasure.map (fun ω => u ω t x)) :=
          congrArg (fun μ : Measure ℝ => eLpNorm (id : ℝ → ℝ) 12 μ) he
        _ = _ := eLpNorm_map_measure measurable_id.aestronglyMeasurable (hEvalRef (t, x)).aemeasurable
    have hb := hi.le.trans (hTwelfth (t, x)).2
    exact ⟨⟨(hEvalCopy V (t, x)).aestronglyMeasurable, hb.trans_lt ENNReal.ofReal_lt_top⟩, hb⟩
  · intro V hV
    exact exists_continuousReplayConvolutionPart canonicalWhiteNoise hη.le u V.field
      (hEvalCopy V) hEvalRef (hCopyLaw V hV) hMild hTwelfth
  · intro V hV T hT
    exact regularizedReplayConvolution_twelfthNormBounds canonicalWhiteNoise hη.le u V.field
      (hEvalCopy V) hEvalRef (hCopyLaw V hV) hMild hTwelfth hT
  · intro V hV
    let X (z : TemperedSurfaceDomain) (a : AuxiliarySample (auxiliaryMeasure gaussianNoiseMeasure ν)
        (replayPairSeedLaw slots)) := regularizedTentConvolutionPart V.field a z.1 z.2
    have hMeas (z : TemperedSurfaceDomain) : Measurable (X z) := by
      by_cases ht : 0 < (z.1 : ℝ)
      · simpa only [X, regularizedTentConvolutionPart, if_pos ht] using
          (hEvalCopy V (z.1, z.2)).sub_const (heatFlow tent z.1 z.2)
      · simp only [X, regularizedTentConvolutionPart, if_neg ht]
        exact measurable_const
    have hEst (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
        (∀ z : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N → eLpNorm (X z) 12 P₁ ^ 2 ≤ ENNReal.ofReal C) ∧
        ∀ z w : TemperedSurfaceDomain, (z.1 : ℝ) ≤ N → (w.1 : ℝ) ≤ N →
          eLpNorm (X z - X w) 12 P₁ ^ 2 ≤ ENNReal.ofReal (C * (|z.2 - w.2| + Real.sqrt |(z.1 : ℝ) - w.1|)) := by
      let C := (44 * regularizedTwelfthMomentBound N / Real.sqrt Real.pi) * (1 + Real.sqrt N)
      obtain ⟨hC, hPoint, hInc⟩ := regularizedReplayConvolution_twelfthNormBounds
        canonicalWhiteNoise hη.le u V.field (hEvalCopy V) hEvalRef (hCopyLaw V hV) hMild hTwelfth (Nat.cast_nonneg N)
      exact ⟨C, hC, fun z hz => hPoint (z.1, z.2) ⟨z.1.property, hz⟩,
        fun z w hz hw => hInc (z.1, z.2) (w.1, w.2) ⟨z.1.property, hz⟩ ⟨w.1.property, hw⟩⟩
    obtain ⟨Z, hZ, he, _⟩ := exists_measurable_temperedPath_version_of_twelfthNorms
      (P := P₁) (X := X) (fun z => (hMeas z).aemeasurable) hEst
    exact ⟨Z, hZ, he⟩
  · intro hNonneg φ hφ B hB hφB T hT primitive
    let P₀ := auxiliaryMeasure gaussianNoiseMeasure ν
    have hClock : Monotone (sourceGridClock p.mesh) :=
      monotone_nat_of_le_succ fun _ => le_add_of_nonneg_right p.mesh_pos.le
    let stop := sourceGridClock p.mesh slots
    let t := min T stop
    have hs₀ : 0 ≤ stop := hClock (Nat.zero_le slots)
    have ht₀ : 0 ≤ t := le_min hT hs₀
    have hslots : 0 < slots := by
      change 0 < 2 ^ N + 4 * n
      positivity
    obtain ⟨i, ht⟩ := exists_mem_chronologicalSlot (sourceGridClock p.mesh) hslots ht₀ (min_le_right _ _)
    let read (a : Signs slots × AuxiliarySample gaussianNoiseMeasure ν) :=
      ∫ r in 0..t, ∫ x, φ x * regularizedDriftSource η (U a.1).control (U a.1).field a.2 r x
    have hRead : Measurable read := measurable_from_prod_countable_right fun e =>
      (F₀.measurable_testedSourcePrimitive ht₀ ht₀ _
        (predictable_regularizedDriftSource η _ _ (U e).control_predictable (U e).field_predictable) hφ).mono
        (F₀.filtration.le _) le_rfl
    have hMain := (hCenteredSlots hNonneg φ hφ B hB hφB).2.2 i t ht
    have hmesh : (i.val : ℝ) * p.mesh ≤ T := by
      rw [← sourceGridClock_eq_mul]
      exact ht.1.trans (min_le_left _ _)
    have hRateBound : 2 * (i.val + 1) * (B * p.mesh) ^ 2 ≤ 2 * (T + p.mesh) * B ^ 2 * p.mesh := by
      have hm := p.mesh_pos.le
      calc
        _ = 2 * ((i.val : ℝ) * p.mesh + p.mesh) * B ^ 2 * p.mesh := by ring
        _ ≤ _ := by gcongr
    have hp (V : RegularizedReplayState W₁ η d) (e : Signs slots × Signs slots → Signs slots)
        (he : Measurable e)
        (hMap : P₁.map (fun z => (e (auxiliarySnd z), auxiliaryFst z)) = (fairSigns slots).prod P₀)
        (hField : ∀ z r x, 0 < r → V.field z r x = (U (e (auxiliarySnd z))).field (auxiliaryFst z) r x)
        (hControl : ∀ z r x, 0 < r → V.control z r x = (U (e (auxiliarySnd z))).control (auxiliaryFst z) r x) :
        MemLp (primitive V) 2 P₁ ∧
          (∫ z, primitive V z ^ 2 ∂P₁) ≤ 2 * (T + p.mesh) * B ^ 2 * p.mesh := by
      let f (z : AuxiliarySample P₀ (replayPairSeedLaw slots)) := (e (auxiliarySnd z), auxiliaryFst z)
      have hf : Measurable f := (he.comp measurePreserving_auxiliary_snd.measurable).prodMk
        measurePreserving_auxiliary_fst.measurable
      have hEq : ∀ z, primitive V z = read (f z) := by
        intro z
        let rate (r : ℝ) := ∫ x, φ x * regularizedDriftSource η V.control V.field z r x
        have hEqTime : primitive V z = ∫ r in 0..t, rate r := by
          change (∫ r in 0..T, rate r) = _
          by_cases hTs : T ≤ stop
          · rw [show t = T from min_eq_left hTs]
          · rw [show t = stop from min_eq_right (le_of_not_ge hTs)]
            apply testedSourcePrimitive_eq_end hs₀ (le_of_not_ge hTs)
            intro r hr
            have h0 := hs₀.trans_lt hr
            have hzero (x : ℝ) : V.control z r x = 0 := (hControl z r x h0).trans
              (hSupp (e (auxiliarySnd z)) (auxiliaryFst z) r x (fun hz => hr.not_ge hz.1.2))
            simp [rate, regularizedDriftSource, hzero]
        rw [hEqTime]
        dsimp only [rate, read]
        rw [intervalIntegral.integral_of_le ht₀, intervalIntegral.integral_of_le ht₀]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with r hr
        simp only [regularizedDriftSource, f, hControl z r _ hr.1, hField z r _ hr.1]
      refine ⟨MemLp.ae_eq (ae_of_all _ fun z => (hEq z).symm)
        (hMain.1.comp_measurePreserving ⟨hf, hMap⟩), ?_⟩
      simp_rw [hEq]
      rw [← integral_map hf.aemeasurable (hRead.pow_const 2).aestronglyMeasurable, hMap]
      exact hMain.2.trans hRateBound
    obtain ⟨hMapL, hMapR⟩ := replayPair_base_sign_laws (P := P₀) slots
    exact ⟨hp L Prod.fst measurable_fst hMapL hL hLc, hp R Prod.snd measurable_snd hMapR hR' hRc⟩

end SBM
