import SBM.ChronologicalResponseReadout
import SBM.TerminalFourFieldResponse
import SBM.FiniteResponseCellSums

open Filter Set MeasureTheory ProbabilityTheory
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionInteriorCutoff

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {d : BoundedPredictableField F}
variable {proposal : ∀ j, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m j) RX}
variable {U : Signs n → RegularizedReplayState W η d}

set_option maxHeartbeats 1600000 in
/-- The actual conditional stopped responses on the finitely many
start cells give one raw chronological test with a positive integrated
response and a survival gate of order the mesh. -/
theorem response_cells_to_raw_test
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) (N : ℕ) (α γ low high c κ θ : ℝ)
    {Y : ℝ → ℝ} (hY : Measurable Y) (hFin : (Y '' Icc (-RX) RX).Finite)
    {a T t : ℝ} (ha : a = sourceGridClock m (i.val+1)) (ht : t ∈ Ico a T)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (VPlus VMinus : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
    {f : ℝ → ℝ}
    (R : TerminalFourFieldResponse (W.withAuxiliary (fairSigns n)) η a T f VPlus VMinus)
    (hFrozenP : ∀ r ∈ Icc a T, ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      VPlus.field z r x = H.frozenField i true z.2 z.1 r x)
    (hFrozenM : ∀ r ∈ Icc a T, ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      VMinus.field z r x = H.frozenField i false z.2 z.1 r x)
    (hPlus : ∀ (z : AuxiliarySample P (fairSigns n)) x, R.plus.field z t x = (U (forceSign z.2 i true)).field z.1 t x)
    (hMinus : ∀ (z : AuxiliarySample P (fairSigns n)) x, R.minus.field z t x = (U (forceSign z.2 i false)).field z.1 t x)
    {C B : ℝ} :
    let Q := auxiliaryMeasure P (fairSigns n)
    let μ := (fairSigns n).prod P
    let Ω' := AuxiliarySample P (fairSigns n)
    let read (z : Ω') : Signs n × Ω := (z.2,z.1)
    let G := H.frozenGoodScreen i N α γ low high
    let selectedCenter (z : Ω') := Y (H.frozenCenter i (read z))
    let response (y : ℝ) (z : Ω') :=
      ∫ x, movingCutoff interiorCutoffProfile m θ (t-a) (x-y) * (R.plus.field z t x-R.minus.field z t x)
    let E (y : ℝ) := read ⁻¹' G ∩ {z | selectedCenter z = y}
    let Gt := {p : Signs n × Ω | H.frozenResponseGate i N α γ low high c κ p t}
    let Z (z : Ω') (r x : ℝ) := VPlus.field z r x-VMinus.field z r x
    (∀ y ∈ Y '' Icc (-RX) RX, Integrable (response y) Q) →
    (∀ y ∈ Y '' Icc (-RX) RX, Q (E y) ≠ 0 →
      ∃ (j : Field Ω') (S : FrozenSelectedGrowthStop (W.withAuxiliary (fairSigns n)) a T m κ c low high j Z),
        S.event =ᵐ[Q] E y ∧
        C ≤ (∫ z in {z | t < S.τ z}, response y z ∂Q[|S.event]) ∧
        (Q[|S.event]).real {z | t < S.τ z} ≤ B) →
    C*μ.real G ≤
      (∫ p, (∫ x : ℝ, H.frozenResponseTest i N α γ low high c κ θ Y p t x *
        ((U (forceSign p.1 i true)).field p.2 t x-(U (forceSign p.1 i false)).field p.2 t x)) ∂μ) ∧
    μ.real Gt ≤ B*μ.real G := by
  intro Q μ Ω' read G selectedCenter response E Gt Z hInt hLocal
  classical
  let I := ↥(Y '' Icc (-RX) RX)
  letI : Fintype I := hFin.fintype
  have hBound (z : Ω') : H.frozenCenter i (read z) ∈ Icc (-RX) RX :=
    abs_le.mp ((proposal i (H.state z.2 i)).center_bound z.1)
  let cells (z : Ω') : I := ⟨selectedCenter z,⟨H.frozenCenter i (read z),hBound z,rfl⟩⟩
  let survive := {z : Ω' | frozenSurvivalReadout (H.frozenMass i) a m c κ (read z) t}
  have hRead : MeasurePreserving read Q μ := measurePreserving_auxiliary_signFirst n
  have hG : MeasurableSet G := H.frozenGoodScreen_measurable i N α γ low high
  have hCenter : Measurable selectedCenter := hY.comp ((H.frozenCenter_measurable i).comp hRead.measurable)
  have hSurvive : MeasurableSet survive :=
    (hRead.measurable.prodMk measurable_const) (measurableSet_frozenSurvivalReadout (H.frozenMass_measurable i) _ _ _ _)
  have hCells (y : I) : MeasurableSet {z | cells z = y} := by
    convert measurableSet_eq_fun hCenter (measurable_const (a := y.val)) using 1
    ext z
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have hGt : MeasurableSet Gt :=
    (measurable_id.prodMk measurable_const) (H.frozenResponseGate_measurable i N α γ low high c κ)
  have hSum := finite_response_cell_sums (P := Q) cells (hRead.measurable hG) hCells (fun _ => survive)
    (fun _ => hSurvive) (fun y => response y.val) (fun y => hInt y.val y.property) (L := C) (B := B)
  have hBoth (y : I) (hEy : Q (E y.val) ≠ 0) :
      C ≤ (∫ z in survive, response y.val z ∂Q[|E y.val]) ∧ (Q[|E y.val]).real survive ≤ B := by
    obtain ⟨j,S,hAe,hLower,hUpper⟩ := hLocal y.val y.property hEy
    have hMass (r : ℝ) (hr : r ∈ Icc a T) :
        (fun z => H.frozenMass i (read z) r) =ᵐ[Q] S.M r :=
      EventuallyEq.trans (H.frozenMass_ae_readout i VPlus VMinus (hFrozenP r hr) (hFrozenM r hr))
        (S.mass_version r hr).symm
    have heq := S.survival_readout_cond_ae hm ht hMass hAe
    have hCond : Q[|S.event] = Q[|E y.val] := cond_congr_event hAe
    rw [hCond,setIntegral_congr_set heq] at hLower
    rw [hCond,measureReal_def,measure_congr heq,← measureReal_def] at hUpper
    exact ⟨hLower,hUpper⟩
  have hEl (y : I) : read ⁻¹' G ∩ {z | cells z = y} = E y.val := by
    ext z
    exact and_congr_right fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have hPass (y : I) (hy : Q (read ⁻¹' G ∩ {z | cells z = y}) ≠ 0) :
      C ≤ (∫ z in survive, response y.val z ∂Q[|read ⁻¹' G ∩ {z | cells z = y}]) ∧
        (Q[|read ⁻¹' G ∩ {z | cells z = y}]).real survive ≤ B := by
    rw [hEl y] at hy ⊢
    exact hBoth y hy
  have hSum' := hSum (fun y h => (hPass y h).1) (fun y h => (hPass y h).2)
  have hEqG : Q.real (read ⁻¹' G) = μ.real G :=
    congrArg ENNReal.toReal (hRead.measure_preimage hG.nullMeasurableSet)
  have hEqGt : Q.real (read ⁻¹' Gt) = μ.real Gt :=
    congrArg ENNReal.toReal (hRead.measure_preimage hGt.nullMeasurableSet)
  have hGateEq : {z ∈ read ⁻¹' G | z ∈ survive} = read ⁻¹' Gt := by
    ext z
    simp only [Gt,frozenResponseGate,mem_setOf_eq,mem_preimage,survive,G,ha]
  have hPair : Measurable (fun p : Signs n × Ω => ∫ x, H.frozenResponseTest i N α γ low high c κ θ Y p t x *
        ((U (forceSign p.1 i true)).field p.2 t x-(U (forceSign p.1 i false)).field p.2 t x)) := by
    have hIn (b : Bool) : Measurable (fun p : (Signs n × Ω) × ℝ =>
        (U (forceSign p.1.1 i b)).field p.1.2 t p.2) := by
      have hSrc : Measurable (fun p : Signs n × (Ω × ℝ) =>
          (U (forceSign p.1 i b)).field p.2.1 t p.2.2) := by
        apply measurable_from_prod_countable_right
        intro e
        exact ((U (forceSign e i b)).field_predictable.mono F.predictable_le le_rfl).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      exact hSrc.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have hArg : Measurable (fun p : (Signs n × Ω) × ℝ => (p.1,(t,p.2))) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    exact (((H.frozenResponseTest_measurable i N α γ low high c κ θ hY).comp hArg).mul
      ((hIn true).sub (hIn false))).stronglyMeasurable.integral_prod_right'.measurable
  have hTest := integral_map (μ := Q) hRead.measurable.aemeasurable hPair.aestronglyMeasurable
  rw [hRead.map_eq] at hTest
  have hVal (z : Ω') : (∫ x, H.frozenResponseTest i N α γ low high c κ θ Y (read z) t x *
        ((U (forceSign z.2 i true)).field z.1 t x-(U (forceSign z.2 i false)).field z.1 t x)) =
      (read ⁻¹' Gt).indicator (fun z => response (selectedCenter z) z) z := by
    have hx : read z ∈ Gt ↔ H.frozenResponseGate i N α γ low high c κ (read z) t := Iff.rfl
    by_cases hGz : read z ∈ Gt
    · rw [indicator_of_mem (show z ∈ read ⁻¹' Gt from hGz)]
      unfold response
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        unfold frozenResponseTest
        dsimp only
        rw [if_pos (hx.mp hGz), ← hPlus, ← hMinus, ← ha]
    · rw [indicator_of_notMem (show z ∉ read ⁻¹' Gt from hGz)]
      simp [frozenResponseTest, if_neg (fun h => hGz (hx.mpr h))]
  have hVal' : (∫ p, (∫ x : ℝ, H.frozenResponseTest i N α γ low high c κ θ Y p t x *
      ((U (forceSign p.1 i true)).field p.2 t x-(U (forceSign p.1 i false)).field p.2 t x)) ∂μ) =
      ∫ z in read ⁻¹' Gt, response (selectedCenter z) z ∂Q := by
    rw [hTest]
    calc
      _ = ∫ z, (read ⁻¹' Gt).indicator (fun z => response (selectedCenter z) z) z ∂Q :=
        integral_congr_ae (ae_of_all _ hVal)
      _ = _ := integral_indicator (hRead.measurable hGt)
  have hLower := hSum'.1
  have hUpper := hSum'.2
  change C*Q.real (read ⁻¹' G) ≤ ∫ z in {z ∈ read ⁻¹' G | z ∈ survive}, response (selectedCenter z) z ∂Q at hLower
  change Q.real {z ∈ read ⁻¹' G | z ∈ survive} ≤ B*Q.real (read ⁻¹' G) at hUpper
  rw [hEqG,hGateEq] at hLower hUpper
  rw [hVal',← hEqGt]
  exact ⟨hLower,hUpper⟩

end SBM.RegularizedFiniteReplayHistory
