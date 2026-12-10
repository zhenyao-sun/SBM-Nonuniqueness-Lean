import SBM.ReferenceSelectedSource
import SBM.ChronologicalCanonicalLaw
import SBM.ChronologicalDriftEnergy
import SBM.ShiftedSourceCoordinate
import SBM.ChronologicalReferenceSlot
import SBM.StoppedSourceDensityCancellation
import SBM.ChronologicalTestedSource
import SBM.ReferenceSourceIntegrability
import SBM.ReferenceSourceVariation

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Classical
open SBM.SelectionSignLaw SBM.SelectionSignProjection SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω Seed : Type} [MeasurableSpace Ω] [MeasurableSpace Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- Boundaries of a chronological proposal grid with mesh duration (m). -/
def sourceGridClock (m : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => sourceGridClock m i + m

set_option maxHeartbeats 1000000 in
/-- Start-measurable proposal centers and selection events on a
reference field give one full finite signed experiment with the
reference sample marginal and the product law of signs, seed and
shifted canonical noise. -/
theorem WhiteNoise.exists_referenceGrid_signExperiment (W : WhiteNoise F)
    {η m D R Rw RX : ℝ} (hη : 0 < η) (hm : 0 < m) (hD : 0 < D) (n : ℕ)
    (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet[F.filtration (sourceGridClock m i)] (A i))
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable[F.filtration (sourceGridClock m i)] (X i))
    (hXb : ∀ i ω, |X i ω| ≤ RX)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hL : LipschitzWith Lw w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hU : ∀ T : ℝ, ∃ M : ℝ, ∀ p : SpaceTime, p.1 ≤ T →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hum : ∀ t > 0, ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t y ∧
      ∀ᵐ ω ∂P, u ω t y = heatFlow tent t y + W.walshIntegral.integral g ω)
    {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed) :
    ∃ (Y : ℕ → ℝ → Ω → ℝ) (G : ℕ → Ω → ℝ → ℝ)
      (L : ℕ → Bool → Ω → ℝ) (k : ℕ → Bool → PredictableL2 F),
      let clock := sourceGridClock m
      let τ (i : ℕ) (ω : Ω) := sourceStopTime m (clock i) D (fun t => Y i t ω) (G i ω)
      let Lset (e : Signs n) := chronologicalDensity (fun i => L i (extendSigns e i)) n
      let source (e : Signs n) (i : ℕ) := selectedReplayControl (A i) (clock i) m
        (signValue (extendSigns e i) * tilt D / Real.sqrt m)
        (fun ω => SelectionSourceBudget.sourceBump m (X i ω) w) (Y i) (τ i)
      (∀ i, ∀ᵐ ω ∂P, ∀ r, G i ω r =
        ∫ y, SelectionSourceBudget.sourceBump m (X i ω) w y * regularizedCoeff η (u ω r y)) ∧
      (∀ i, IsStoppingTime F.filtration (τ i)) ∧
      (∀ i ω, Continuous (fun t => Y i t ω)) ∧
      (∀ i, Y i (clock i) =ᵐ[P] 0) ∧
      (∀ i ω, IntervalIntegrable (G i ω) volume (clock i) (clock (i + 1))) ∧
      (∀ e i, Measurable[F.predictable] (fun z : Ω × SpaceTime => source e i z.1 z.2.1 z.2.2)) ∧
      (∀ i e z, z.2.1 ∉ Ioc (clock i) (clock (i + 1)) → (k i e).val z = 0) ∧
      (∀ i e, ∀ᵐ ω ∂P, ω ∉ A i → ∀ᵐ p ∂intensity, (k i e).val (ω, p) = 0) ∧
      (∀ i e r, r ∈ Ioc (clock i) (clock (i + 1)) → ∀ᵐ ω ∂P, ∀ y, (k i e).val (ω, r, y) =
        if ω ∈ A i ∧ r ≤ τ i ω then
          clippedTiltDrift ((if e then 1 else -1) * tilt D / Real.sqrt m) (Y i r ω) *
            SelectionSourceBudget.sourceBump m (X i ω) w y else 0) ∧
      (∀ i e r, r ≤ clock (i + 1) → P[L i e | F.filtration r] =ᵐ[P] fun ω => if ω ∈ A i then
        denominator (if e then 1 else -1) (tilt D) (Real.sqrt m) (Y i (min r (τ i ω)) ω) else 1) ∧
      (∀ i e r, r ∈ Ioc (clock i) (clock (i + 1)) →
        let b := fun ω => SelectionSourceBudget.sourceBump m (X i ω) w
        let k := selectedReplayControl (A i) (clock i) m (signValue e * tilt D / Real.sqrt m) b (Y i) (τ i)
        ∀ᵐ ω ∂P, ∀ y, P[L i e | F.filtration r] ω * regularizedDriftSource η k u ω r y =
          signValue e * (if ω ∈ A i ∧ r ≤ τ i ω then
            tilt D / Real.sqrt m * b ω y * regularizedCoeff η (u ω r y) else 0)) ∧
      (∀ (i : Fin n) (test : Signs n → Ω → ℝ),
        (∀ e, Measurable[F.filtration (clock i)] (test e)) →
        (∀ e e', (∀ j : Fin n, j.val < i.val → e j = e' j) → test e = test e') →
        ∀ C ≥ 0, (∀ e, ∀ᵐ ω ∂P, |test e ω| ≤ C) →
        ∀ (φ : ℝ → ℝ), Measurable φ → ∀ B ≥ 0, (∀ x, |φ x| ≤ B) →
        let J (e : Signs n) (r : ℝ) (ω : Ω) := ∫ x, φ x * regularizedDriftSource η (source e i) u ω r x
        signMean (fun e => ∫ ω, test e ω * (∫ r in clock i..clock (i + 1), J e r ω)
          ∂likelihoodMeasure P (Lset e)) = 0) ∧
      ((∀ x, 0 ≤ w x) → ∀ (e : Signs n) (i : Fin n) t, t ∈ Icc (clock i) (clock (i + 1)) →
        ∀ (φ : ℝ → ℝ), Measurable φ → ∀ B ≥ 0, (∀ x, |φ x| ≤ B) →
        ∀ᵐ ω ∂P, |∫ r in clock i..t, ∫ x, φ x * regularizedDriftSource η (source e i) u ω r x| ≤ B * m) ∧
      ∃ (hLm : ∀ e, Measurable (Lset e)) (hLp : ∀ e, ∀ᵐ ω ∂P, 0 < Lset e ω)
        (hQ : ∀ e, IsProbabilityMeasure (likelihoodMeasure P (Lset e)))
        (W' : ∀ e : Signs n, WhiteNoise (F.ofLikelihood (hLm e) (hLp e))),
        (∀ e r, (W' e).value r =ᵐ[P] W.shiftedWalshValue
          (PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) (fun i => k i (extendSigns e i)))
          r.predictableIndicator) ∧
        (∀ e, letI := hQ e
          let F' := F.ofLikelihood (hLm e) (hLp e)
          let d : BoundedPredictableField F' := BoundedPredictableField.freeHeat tent
            continuous_tent.measurable (R := 1) (fun y => by
              rw [abs_of_nonneg (tent_nonneg y)]
              exact tent_le_one y)
          let K := PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) (fun i => k i (extendSigns e i))
          ∀ t > 0, ∀ y, ControlledMildAt (W' e) η d (fun ω r z => K.val (ω, r, z)) u t y) ∧
        (∀ e, (likelihoodMeasure P (Lset e)).map seed = P.map seed) ∧
        (∀ e T, ∃ M : ℝ, ∀ p : SpaceTime, p.1 ≤ T →
          Integrable (fun ω => u ω p.1 p.2 ^ 2) (likelihoodMeasure P (Lset e)) ∧
            (∫ ω, u ω p.1 p.2 ^ 2 ∂likelihoodMeasure P (Lset e)) ≤ M) ∧
        (∀ e, letI := hQ e
          let F' := F.ofLikelihood (hLm e) (hLp e)
          let d : BoundedPredictableField F' := BoundedPredictableField.freeHeat tent
            continuous_tent.measurable (R := 1) (fun y => by
              rw [abs_of_nonneg (tent_nonneg y)]
              exact tent_le_one y)
          ∀ t > 0, ∀ y, ControlledMildAt (W' e) η d (chronologicalFieldSum (source e) n) u t y) ∧
        (∀ e i, i < n → letI := hQ e
          let F' := F.ofLikelihood (hLm e) (hLp e)
          let d : BoundedPredictableField F' := BoundedPredictableField.freeHeat tent
            continuous_tent.measurable (R := 1) (fun y => by
              rw [abs_of_nonneg (tent_nonneg y)]
              exact tent_le_one y)
          ∃ B : ℝ → Ω → ℝ, (∀ ω, Continuous (fun t => B t ω)) ∧
            (∀ t, B t =ᵐ[likelihoodMeasure P (Lset e)] (W' e).walshProcess
              (PredictableL2.ofStartMeasurableBump (F := F')
                (hs := by
                  induction i with
                  | zero => exact le_rfl
                  | succ i hi => exact hi.trans (le_add_of_nonneg_right hm.le))
                (le_add_of_nonneg_right hm.le) hm (hX i) hL.continuous.measurable hunit) t) ∧
            ∃ V : RegularizedSelectedReplaySlot (W' e) η (clock i) m D
                (signValue (extendSigns e i) * tilt D / Real.sqrt m) d
                (chronologicalFieldSum (source e) i) (A i)
                (fun ω => SelectionSourceBudget.sourceBump m (X i ω) w) B,
              V.field = u ∧ V.coordinate = Y i ∧ V.stopping = τ i) ∧
        (chronologicalSignChoice P Lset).map Prod.snd = P ∧
        (chronologicalSignChoice P Lset).map (fun p => (p.1, seed p.2, (W' p.1).canonicalSample p.2)) =
          (fairSigns n).prod ((P.map seed).prod gaussianNoiseMeasure) ∧
        (∀ i e, Measurable[F.filtration (clock (i + 1))] (L i e)) ∧
        (∀ i e, ∀ᵐ ω ∂P, L i e ω ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
        (∀ i e, P[L i e | F.filtration (clock i)] =ᵐ[P] 1) ∧
        (∀ i, ∀ᵐ ω ∂P, L i true ω + L i false ω = 2) ∧
        (∀ i t, t ≥ 0 → Measurable[F.filtration t] (Y i t)) ∧
        (∀ i t, Y i t =ᵐ[P] W.walshProcess
          (PredictableL2.ofStartMeasurableBump
            (hs := by
              induction i with
              | zero => exact le_rfl
              | succ i hi => exact hi.trans (le_add_of_nonneg_right hm.le))
            (le_add_of_nonneg_right hm.le) hm (hX i) hL.continuous.measurable hunit) t) := by
  let clock := sourceGridClock m
  have hc₀ : clock 0 = 0 := rfl
  have hc : Monotone clock := by
    apply monotone_nat_of_le_succ
    intro i
    exact le_add_of_nonneg_right hm.le
  have hslot (i : ℕ) := W.exists_referenceSelectedSource hη (hc₀ ▸ hc (Nat.zero_le i)) hm hD
    (hA i) (hX i) (hXb i) hL hR hw₀ hunit hRw hwb u hu (Classical.choose_spec (hU (clock (i + 1))))
  choose Y G L k hLm hLb hG hτ hYc hYm hYe hY₀ hGi hStart hCond hCancel hSupp hReject hFormula hLocal using hslot
  obtain ⟨hLsetm, hLsetp, W', hW', hMarginal, hBase⟩ :=
    W.exists_chronological_signs_baseLaw clock hc hc₀ n L k hLm hLb hStart
      (fun i _ => hCancel i) (fun i _ => hSupp i) (fun i _ => hLocal i) hseed
  let Lset (e : Signs n) := chronologicalDensity (fun i => L i (extendSigns e i)) n
  have hQ (e : Signs n) : IsProbabilityMeasure (likelihoodMeasure P (Lset e)) := by
    apply likelihoodMeasure_isProbability
    · exact chronologicalDensity_integrable (fun i => L i (extendSigns e i))
        (fun i => (hLm i _).mono (F.filtration.le _) le_rfl) (fun i => hLb i _) n
    · exact (hLsetp e).mono fun _ h => h.le
    · exact chronologicalDensity_integral_eq_one F.filtration clock hc
        (fun i => L i (extendSigns e i)) (fun i => hLm i _) (fun i => hLb i _) (fun i => hStart i _) n
  let K (e : Signs n) := PredictableL2.finsetLinear (Finset.range n) (fun _ => 1)
    (fun i => k i (extendSigns e i))
  have hCap (e : Signs n) : ∀ᵐ ω ∂P, Lset e ω ≤ (3 / 2 : ℝ) ^ n :=
    (chronologicalDensity_mem_Icc (fun i => L i (extendSigns e i)) (fun i => hLb i _) n).mono
      fun _ h => h.2
  have hEnergy (e : Signs n) : ∃ C ≥ 0, ∀ᵐ ω ∂P,
      (∫ p, (K e).val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2 := by
    apply PredictableL2.chronological_rowEnergy_bound clock hc _ n (fun i _ z hz => hSupp i _ z hz)
    intro i
    obtain ⟨C, hC, hR, _⟩ := hLocal i (extendSigns e i)
    exact ⟨C, hC, hR⟩
  let dSet (e : Signs n) : BoundedPredictableField (F.ofLikelihood (hLsetm e) (hLsetp e)) :=
    BoundedPredictableField.freeHeat tent continuous_tent.measurable (R := 1) (fun y => by
      rw [abs_of_nonneg (tent_nonneg y)]
      exact tent_le_one y)
  have hMild (e : Signs n) (t : ℝ) (ht : 0 < t) (y : ℝ) :
      letI := hQ e
      ControlledMildAt (W' e) η (dSet e) (fun ω r z => (K e).val (ω, r, z)) u t y := by
    letI := hQ e
    obtain ⟨C, hC, hR⟩ := hEnergy e
    have heq := W.regularized_mild_under_likelihood (hLsetm e) (hLsetp e)
      (by positivity : 0 ≤ (3 / 2 : ℝ) ^ n) (hCap e) (K e) hC hR (W' e) (hW' e)
      η u (fun _ => heatFlow tent) hum t ht y
    simpa only [ControlledMildAt, dSet, BoundedPredictableField.freeHeat, if_pos ht.le] using heq
  let τj (j : ℕ) (ω : Ω) := sourceStopTime m (clock j) D (fun t => Y j t ω) (G j ω)
  let bj (j : ℕ) (ω : Ω) := SelectionSourceBudget.sourceBump m (X j ω) w
  let aj (e : Signs n) (j : ℕ) := signValue (extendSigns e j) * tilt D / Real.sqrt m
  let row (j : ℕ) (e : Bool) := selectedReplayControl (A j) (clock j) m
    (signValue e * tilt D / Real.sqrt m) (bj j) (Y j) (τj j)
  let source (e : Signs n) (j : ℕ) := row j (extendSigns e j)
  have hRowPred (j : ℕ) (e : Bool) : Measurable[F.predictable] (fun z : Ω × SpaceTime => row j e z.1 z.2.1 z.2.2) := by
    have hj : 0 ≤ clock j := hc₀ ▸ hc (Nat.zero_le j)
    have hjT : clock j ≤ clock j + m := le_add_of_nonneg_right hm.le
    exact F.predictable_selectedReplayControl hj (hA j) (bj j)
      (PredictableL2.ofStartMeasurableBump hj hjT hm (hX j) hL.continuous.measurable hunit)
      rfl (Y j) (fun t ht => hYm j t (hj.trans ht.1)) (fun ω => (hYc j ω).continuousOn)
      (hτ j) (fun ω => hj.trans
        (show τj j ω ∈ Icc (clock j) (clock j + m) from
          (clampedFirstHit_spec hjT (fun _ h => h.1)).1).1)
  have hbPred (e : Signs n) (j : ℕ) : Measurable[F.predictable] (fun z : Ω × SpaceTime => source e j z.1 z.2.1 z.2.2) :=
    hRowPred j (extendSigns e j)
  have hWb (j : ℕ) (ω : Ω) (y : ℝ) : |bj j ω y| ≤ m ^ (-(1 / 4 : ℝ)) * Rw := by
    rw [show bj j ω y = SelectionSourceBudget.sourceBump m (X j ω) w y from rfl,
      SelectionSourceBudget.sourceBump, abs_mul, abs_of_nonneg (Real.rpow_nonneg hm.le _)]
    exact mul_le_mul_of_nonneg_left (hwb _) (Real.rpow_nonneg hm.le _)
  let Wmax := RX + Real.sqrt m * R
  have hWs (j : ℕ) (ω : Ω) (y : ℝ) (hy : y ∉ Icc (-Wmax) Wmax) : bj j ω y = 0 := by
    have hy' : Wmax < |y| := lt_of_not_ge fun h => hy (abs_le.mp h)
    have hXy : |y| ≤ |y - X j ω| + |X j ω| := by
      simpa only [sub_add_cancel] using abs_add_le (y - X j ω) (X j ω)
    have hb : R < |(y - X j ω) / Real.sqrt m| := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hm), lt_div_iff₀ (Real.sqrt_pos.mpr hm)]
      dsimp [Wmax] at hy'
      linarith [hXb j ω]
    exact show m ^ (-(1 / 4 : ℝ)) * w ((y - X j ω) / Real.sqrt m) = 0 by rw [hw₀ _ hb, mul_zero]
  have hSourceI (j : ℕ) (a : ℝ) (C : ℝ → Ω → ℝ)
      (hC : Measurable[F.predictable] (fun z : Ω × SpaceTime =>
        selectedReplayControl (A j) (clock j) m a (bj j) C (τj j) z.1 z.2.1 z.2.2)) :=
    integrable_regularizedSelectedSource hη.le (hc₀ ▸ hc (Nat.zero_le j)) (A j) (bj j) C (τj j)
      (mul_nonneg (Real.rpow_nonneg hm.le _) hRw) (hWb j) (hWs j) u (hu.mono F.predictable_le le_rfl)
      (Classical.choose_spec (hU (clock (j + 1)))) (hC.mono F.predictable_le le_rfl)
  have hFullMild (e : Signs n) (t : ℝ) (ht : 0 < t) (y : ℝ) :
      letI := hQ e
      ControlledMildAt (W' e) η (dSet e) (chronologicalFieldSum (source e) n) u t y := by
    letI := hQ e
    let Q := likelihoodMeasure P (Lset e)
    have hqp : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hfit (j : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ p ∂intensity,
        (k j (extendSigns e j)).val (ω, p) = source e j ω p.1 p.2 := by
      have hMeas : MeasurableSet {z : Ω × SpaceTime |
          (k j (extendSigns e j)).val z = source e j z.1 z.2.1 z.2.2} :=
        measurableSet_eq_fun ((k j (extendSigns e j)).predictable.mono F.predictable_le le_rfl)
          ((hbPred e j).mono F.predictable_le le_rfl)
      apply (Measure.ae_ae_comm hMeas).mpr
      apply ae_of_all
      intro p
      by_cases hp : p.1 ∈ Ioc (clock j) (clock (j + 1))
      · filter_upwards [hFormula j (extendSigns e j) p.1 hp] with ω he
        rw [he p.2]
        change _ = if ω ∈ A j ∧ p.1 ∈ Ioc (clock j) (clock j + m) ∧ p.1 ≤ τj j ω then
          clippedTiltDrift (aj e j) (Y j p.1 ω) * bj j ω p.2 else 0
        by_cases h : ω ∈ A j ∧ p.1 ≤ τj j ω
        · have hs' : ω ∈ A j ∧ p.1 ∈ Ioc (clock j) (clock j + m) ∧ p.1 ≤ τj j ω := ⟨h.1, hp, h.2⟩
          rw [if_pos h, if_pos hs']
          rfl
        · have hs' : ¬(ω ∈ A j ∧ p.1 ∈ Ioc (clock j) (clock j + m) ∧ p.1 ≤ τj j ω) :=
            fun hh => h ⟨hh.1, hh.2.2⟩
          rw [if_neg h, if_neg hs']
      · apply ae_of_all
        intro ω
        rw [hSupp j _ (ω, p) hp]
        unfold source row selectedReplayControl
        exact (if_neg (fun hh => hp hh.2.1)).symm
    have hfitSum : ∀ᵐ ω ∂Q, ∀ᵐ p ∂intensity, (K e).val (ω, p) = chronologicalFieldSum (source e) n ω p.1 p.2 := by
      filter_upwards [(ae_all_iff.mpr hfit).filter_mono hqp.ae_le] with ω hf
      filter_upwards [ae_all_iff.mpr hf] with p hp
      change (∑ j ∈ Finset.range n, (1 : ℝ) * (k j (extendSigns e j)).val (ω, p)) =
        ∑ j ∈ Finset.range n, source e j ω p.1 p.2
      simp only [one_mul, hp]
    exact (hMild e t ht y).congr_control_before_ae (hfitSum.mono fun _ h => h.mono fun _ hp _ _ => hp)
  have hUQ (e : Signs n) (T : ℝ) : ∃ M : ℝ, ∀ p : SpaceTime, p.1 ≤ T →
    Integrable (fun ω => u ω p.1 p.2 ^ 2) (likelihoodMeasure P (Lset e)) ∧
      (∫ ω, u ω p.1 p.2 ^ 2 ∂likelihoodMeasure P (Lset e)) ≤ M := by
    let Q := likelihoodMeasure P (Lset e)
    obtain ⟨M, hU'⟩ := hU T
    let C : ℝ := (3 / 2 : ℝ) ^ n
    have hDom : Q ≤ ENNReal.ofReal C • P := likelihoodMeasure_le_smul (hCap e)
    refine ⟨C * M, fun p hp => ?_⟩
    have hi' : Integrable (fun ω => u ω p.1 p.2 ^ 2) (ENNReal.ofReal C • P) :=
      (integrable_smul_measure (by unfold C; positivity) ENNReal.ofReal_ne_top).mpr (hU' p hp).1
    refine ⟨hi'.mono_measure hDom, (integral_mono_measure hDom (ae_of_all _ fun _ => sq_nonneg _) hi').trans ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by unfold C; positivity), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hU' p hp).2 (by unfold C; positivity)
  refine ⟨Y, G, L, k, hG, hτ, hYc, hY₀, hGi, hbPred, hSupp, hReject, hFormula, hCond, ?_, ?_, ?_, hLsetm, hLsetp, hQ, W', hW',
    ?_, ?_, hUQ, ?_, ?_, hMarginal, hBase, hLm, hLb, hStart, hCancel, hYm, hYe⟩
  · intro i e r hr b k
    exact stoppedSource_conditionalDensity_mul hm hD (A i) (Y i) (G i) b u
      (fun ω => (hYc i ω).continuousOn) (hY₀ i) (hGi i) (L i) (hCond i) e hr
  · intro i test hTest hPast C hC hTestB φ hφ B hB hφB J
    let s := clock i.val
    have hs : 0 ≤ s := hc₀ ▸ hc (Nat.zero_le i.val)
    have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
    let zctrl := selectedReplayControl (A i) s m (tilt D / Real.sqrt m) (bj i) (fun _ _ => 0) (τj i)
    let ref := regularizedDriftSource η zctrl u
    have hz : Measurable[F.predictable] (fun z : Ω × SpaceTime => zctrl z.1 z.2.1 z.2.2) :=
      F.predictable_selectedReplayControl hs (hA i) (bj i)
        (PredictableL2.ofStartMeasurableBump hs hsT hm (hX i) hL.continuous.measurable hunit)
        rfl (fun _ _ => 0) (fun _ _ => measurable_const) (fun _ => continuousOn_const)
        (hτ i) (fun ω => hs.trans
          (show τj i ω ∈ Icc s (s + m) from (clampedFirstHit_spec hsT (fun _ h => h.1)).1).1)
    have hrunning (e : Bool) (r : ℝ) (hr : r ∈ Ioc s (s + m)) : ∀ᵐ ω ∂P, ∀ x,
        P[L i e | F.filtration r] ω * regularizedDriftSource η (row i e) u ω r x = signValue e * ref ω r x := by
      filter_upwards [stoppedSource_conditionalDensity_mul hm hD (A i) (Y i) (G i) (bj i) u
        (fun ω => (hYc i ω).continuousOn) (hY₀ i) (hGi i) (L i) (hCond i) e hr] with ω hω x
      rw [hω x]
      change signValue e * (if ω ∈ A i ∧ r ≤ τj i ω then
        tilt D / Real.sqrt m * bj i ω x * regularizedCoeff η (u ω r x) else 0) = signValue e * ref ω r x
      by_cases hgate : ω ∈ A i ∧ r ≤ τj i ω
      · have hh : ω ∈ A i ∧ r ∈ Ioc s (s + m) ∧ r ≤ τj i ω := ⟨hgate.1, hr, hgate.2⟩
        simp only [ref, regularizedDriftSource, zctrl, selectedReplayControl, if_pos hgate, if_pos hh]
        norm_num [clippedTiltDrift, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      · have hh : ¬(ω ∈ A i ∧ r ∈ Ioc s (s + m) ∧ r ≤ τj i ω) := fun h => hgate ⟨h.1, h.2.2⟩
        simp only [ref, regularizedDriftSource, zctrl, selectedReplayControl, if_neg hgate, if_neg hh,
          mul_zero, zero_mul]
    let prior (e : Signs n) := chronologicalDensity (fun k => L k (extendSigns e k)) i
    let weight (e : Signs n) (ω : Ω) := prior e ω * test e ω
    let K : ℝ := (3 / 2) ^ i.val * C
    have hK : 0 ≤ K := by unfold K; positivity
    have hwm (e : Signs n) : Measurable (weight e) := by
      refine (Finset.measurable_prod _ fun j _ => (hLm j _).mono (F.filtration.le _) le_rfl).mul ?_
      exact (hTest e).mono (F.filtration.le _) le_rfl
    have hwb' (e : Signs n) : ∀ᵐ ω ∂P, |weight e ω| ≤ K := by
      filter_upwards [chronologicalDensity_mem_Icc (fun j => L j (extendSigns e j))
        (fun j => hLb j _) i, hTestB e] with ω hω hT
      rw [show weight e ω = prior e ω * test e ω from rfl, abs_mul,
        abs_of_nonneg (le_trans (by positivity) hω.1)]
      exact mul_le_mul hω.2 hT (abs_nonneg _) (by positivity)
    have h := chronological_signMean_centeredTestedSource clock hc hc₀.symm.le L hLm hLb hStart i test hTest hPast
      (fun e => regularizedDriftSource η (row i e) u) ref
      (fun e => predictable_regularizedDriftSource η _ u (hRowPred i e) hu) hφ
      hrunning
    have hMean := h (fun e => ?_) (fun e => ?_)
    have hEq (e : Signs n) : extendSigns e i.val = e i := by simp [extendSigns, i.isLt]
    · simpa only [J, source, hEq] using hMean
    · let field := regularizedDriftSource η (row i (e i)) u
      have hfield := (predictable_regularizedDriftSource η _ u (hRowPred i (e i)) hu).mono F.predictable_le le_rfl
      have hBound : ∀ᵐ ω ∂P, |weight e ω * L i (e i) ω| ≤ K * (3 / 2) := by
        filter_upwards [hwb' e, hLb i (e i)] with ω hwω hLω
        have hL₀ : 0 ≤ L i (e i) ω := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hLω.1
        rw [abs_mul, abs_of_nonneg hL₀]
        exact mul_le_mul hwω hLω.2 hL₀ hK
      have hi := integrable_testedSourceRate_mul (t := s + m) hs field hfield
        (hSourceI i _ (Y i) (hRowPred i (e i))).1
        ((hwm e).mul ((hLm i (e i)).mono (F.filtration.le _) le_rfl)) hφ
        (mul_nonneg hK (by norm_num)) hBound hφB
      convert hi using 1
      funext z
      change weight e z.2 * (∫ x, φ x * field z.2 z.1 x) * L i (e i) z.2 = _
      ring
    · exact integrable_testedSourceRate_mul hs ref
        ((predictable_regularizedDriftSource η _ u hz hu).mono F.predictable_le le_rfl)
        (hSourceI i _ (fun _ _ => 0) hz).1 (hwm e) hφ hK (hwb' e) hφB
  · intro hwn e i t ht φ hφ B hB hφB
    have hInt := (hSourceI i _ (Y i) (hRowPred i (extendSigns e i))).2
    have hVar := regularized_selectedSource_variation (η := η) hm hD (extendSigns e i) (A i) u (bj i)
      (fun ω x => mul_nonneg (Real.rpow_nonneg hm.le _) (hwn ((x - X i ω) / Real.sqrt m)))
      (Y i) (G i) (fun ω => (hYc i ω).continuousOn) (hY₀ i) (hGi i) (hG i)
    filter_upwards [hInt, hVar] with ω hI hV
    have hM := (predictable_regularizedDriftSource η _ u (hbPred e i) hu).mono F.predictable_le le_rfl
    exact abs_testedSourcePrimitive_le_of_variation ht.1 ht.2 hB _
      (hM.comp (measurable_const.prodMk measurable_id)) hI hV hφ hφB
  · intro e F' d K' t ht y
    exact hMild e t ht y
  · intro e
    exact chronologicalLikelihood_map_seed clock hc hc₀ (fun i => L i (extendSigns e i))
      (fun i => hLm i _) (fun i => hLb i _) (fun i => hStart i _) n hseed
  · intro e F' d t ht y
    exact hFullMild e t ht y
  · intro e i hi F' d
    letI := hQ e
    let s := clock i
    let a := signValue (extendSigns e i) * tilt D / Real.sqrt m
    have hs : 0 ≤ s := hc₀ ▸ hc (Nat.zero_le i)
    have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
    let b (ω : Ω) := SelectionSourceBudget.sourceBump m (X i ω) w
    let τ (ω : Ω) := sourceStopTime m s D (fun t => Y i t ω) (G i ω)
    have hτb (ω : Ω) : τ ω ∈ Icc s (s + m) :=
      (clampedFirstHit_spec hsT (fun _ h => h.1)).1
    have hb₁ (ω : Ω) : (∫ y, b ω y ^ 2) = 1 :=
      (SelectionBrownianSource.integral_sourceBump_sq hm (X i ω) w).trans hunit
    let g := PredictableL2.ofStartMeasurableBump (F := F) hs hsT hm (hX i) hL.continuous.measurable hunit
    let g' := PredictableL2.ofStartMeasurableBump (F := F') hs hsT hm (hX i) hL.continuous.measurable hunit
    obtain ⟨C, hC, hR⟩ := hEnergy e
    have hK (r : ℝ) (hr : r ∈ Ioc s (s + m)) : ∀ᵐ ω ∂P, ∀ y, (K e).val (ω, r, y) =
        if ω ∈ A i ∧ r ≤ τ ω then clippedTiltDrift a (Y i r ω) * b ω y else 0 := by
      filter_upwards [hFormula i (extendSigns e i) r hr] with ω he y
      rw [PredictableL2.chronological_val_on_slot clock hc _ n (fun j _ z hz => hSupp j _ z hz)
        hi (ω, r, y) hr]
      exact he y
    obtain ⟨B, _, hBc, hBe, hEq⟩ := W.exists_shiftedSelectedWeight_coordinate
      (hLsetm e) (hLsetp e) (by positivity : 0 ≤ (3 / 2 : ℝ) ^ n) (hCap e) (K e) hC hR
      (W' e) (hW' e) hs hsT (F.filtration.le s _ (hA i)) b hb₁ g g' rfl rfl
      (Y i) (hYc i) (hYm i) (hYe i) τ (hτ i) (fun ω => (hτb ω).1) hK
    let Q := likelihoodMeasure P (Lset e)
    have hqp : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hYeq : ∀ᵐ ω ∂Q, ω ∈ A i → ∀ t ∈ Icc s (τ ω),
        Y i t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (Y i r ω) := by
      filter_upwards [hEq] with ω he hsel t ht
      simpa only [if_pos hsel, min_eq_left ht.2] using he t ⟨ht.1, ht.2.trans (hτb ω).2⟩
    refine ⟨B, hBc, hBe, ?_⟩
    exact (W' e).exists_chronologicalReferenceSlot clock hc (source e) hi rfl d (A i) b B (Y i) (G i) u τ
      (hτ i) hτb (ae_of_all _ fun _ => rfl) (fun ω => (hYc i ω).continuousOn) hYeq (hGi i)
      ((hG i).filter_mono hqp.ae_le) (fun j _ => hbPred e j) rfl
      (fun j _ ω r y hr => by
        unfold source row selectedReplayControl
        exact if_neg (fun hh => hr.not_gt hh.2.1.1))
      hu (hUQ e (s + m)) (hFullMild e)

end SBM
