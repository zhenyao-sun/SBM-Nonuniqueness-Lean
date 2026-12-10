import SBM.CanonicalSelectedSourceCancellation
import SBM.ReferenceSourceIntegrability

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

set_option maxHeartbeats 1900000 in
/-- Compact support of the random-center bump and the actual pointwise
field moments give both joint slot-rate integrability inputs for the
stopped reference likelihood. -/
theorem RegularizedCanonicalSlotAlignment.selected_reference_rates_integrable
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hη : 0 ≤ η) (hm : 0 < m) (i : ℕ) (e : Bool)
    (hA : MeasurableSet[F.filtration (sourceGridClock m i)] (A i))
    (hX : Measurable[F.filtration (sourceGridClock m i)] (X i))
    {RX R B M : ℝ} (hRX : 0 ≤ RX) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hXb : ∀ ω, |X i ω| ≤ RX)
    (hw : Measurable w) (hw₀ : ∀ y, R < |y| → w y = 0)
    (hwB : ∀ y, |w y| ≤ B) (hunit : (∫ y, w y ^ 2) = 1)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hU : ∀ p : SpaceTime, p.1 ≤ sourceGridClock m i + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) :
    let s := sourceGridClock m i
    let ν := volume.restrict (Ioc s (s + m))
    Integrable (fun z : Ω × ℝ => ∫ x, regularizedDriftSource η (J.referenceControl i e) u z.1 z.2 x)
      (P.prod ν) ∧
      Integrable (Function.uncurry (J.occupation i)) (P.prod ν) := by
  intro s ν
  have hClock (j : ℕ) : 0 ≤ sourceGridClock m j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact add_nonneg ih hm.le
  have hs : 0 ≤ s := hClock i
  have hst : s ≤ s + m := le_add_of_nonneg_right hm.le
  let V (ω : Ω) := sourceBump m (X i ω) w
  let r := RX + R * Real.sqrt m
  let B' := m ^ (-(1 / 4 : ℝ)) * B
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hVb (ω : Ω) (x : ℝ) : |V ω x| ≤ B' := by
    unfold V sourceBump B'
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hm.le _)]
    exact mul_le_mul_of_nonneg_left (hwB _) (Real.rpow_nonneg hm.le _)
  have hVsup (ω : Ω) (x : ℝ) (hx : x ∉ Icc (-r) r) : V ω x = 0 := by
    have ha : r < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
    have ht : |x| ≤ |x - X i ω| + |X i ω| := by
      simpa only [sub_add_cancel] using abs_add_le (x - X i ω) (X i ω)
    have hxa : R * Real.sqrt m < |x - X i ω| := by
      dsimp [r] at ha
      linarith only [ha, ht, hXb ω]
    have hW : R < |(x - X i ω) / Real.sqrt m| := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hm), lt_div_iff₀ (Real.sqrt_pos.mpr hm)]
      exact hxa
    unfold V sourceBump
    rw [hw₀ _ hW, mul_zero]
  have hCtrl := (J.referenceControl_predictable hm i e hA hX hw hunit).mono F.predictable_le le_rfl
  have huM := hu.mono F.predictable_le le_rfl
  have hSrc := integrable_regularizedSelectedSource hη hs (A i) V (J.coordinate i)
    (fun ω => sourceStopTime m s D (fun t => J.coordinate i t ω) (J.occupation i ω))
    hB' hVb hVsup u huM hU hCtrl
  have hSrcm : Measurable (fun z : Ω × SpaceTime =>
      regularizedDriftSource η (J.referenceControl i e) u z.1 z.2.1 z.2.2) :=
    (predictable_regularizedDriftSource η _ _ (J.referenceControl_predictable hm i e hA hX hw hunit)
      hu).mono F.predictable_le le_rfl
  have hI {S : Field Ω}
      (hSm : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2))
      (hSi : Integrable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) (noiseProductMeasure P)) :
      Integrable (fun z : Ω × ℝ => ∫ x, S z.1 z.2 x) (P.prod ν) := by
    have hf := integrable_testedSourceRate_mul (t := s + m) hs S hSm hSi
      (A := fun _ => 1) (φ := fun _ => 1) (B := 1) measurable_const measurable_const zero_le_one
      (ae_of_all _ fun _ => by simp) (fun _ => by simp)
    simpa only [one_mul] using hf.swap
  refine ⟨hI hSrcm hSrc.1, ?_⟩
  let g := PredictableL2.ofStartMeasurableBump hs hst hm hX hw hunit
  let k (ω : Ω) (t x : ℝ) := g.val (ω,t,x)
  have hk (ω : Ω) (t x : ℝ) : k ω t x = (Ioc s (s + m)).indicator (fun _ => V ω x) t := rfl
  have hKm : Measurable (fun z : Ω × SpaceTime => k z.1 z.2.1 z.2.2) :=
    g.predictable.mono F.predictable_le le_rfl
  have hK (ω : Ω) (t x : ℝ) : |k ω t x| ≤ B' := by
    rw [hk]
    by_cases ht : t ∈ Ioc s (s + m)
    · rw [indicator_of_mem ht]
      exact hVb ω x
    · rw [indicator_of_notMem ht, abs_zero]
      exact hB'
  have hKS (ω : Ω) (t x : ℝ) (ht : 0 < t)
      (hx : (t,x) ∉ Ioc 0 (s + m) ×ˢ Icc (-r) r) : k ω t x = 0 := by
    rw [hk]
    by_cases ht' : t ∈ Ioc s (s + m)
    · rw [indicator_of_mem ht']
      exact hVsup ω x (fun h => hx ⟨⟨ht, ht'.2⟩, h⟩)
    · exact indicator_of_notMem ht' _
  have hKsi := (integrable_regularizedSource_of_support hη k u hKm huM hB' hK hU hKS).1
  have hKsm := (predictable_regularizedDriftSource η k u g.predictable hu).mono F.predictable_le le_rfl
  refine (hI hKsm hKsi).congr ?_
  have hEvent : ∀ᵐ z ∂P.prod ν, z.2 ∈ Ioc s (s + m) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hEvent, Measure.quasiMeasurePreserving_fst.ae (J.occupation_formula i)] with z hz hβ
  rw [show Function.uncurry (J.occupation i) z = _ from hβ z.2]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    rw [regularizedDriftSource, hk, indicator_of_mem hz]

end SBM
