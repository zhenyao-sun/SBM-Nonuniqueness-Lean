import SBM.FrozenSelectedSourceGain
import SBM.FrozenSelectedPrefixMoment
import SBM.RegularizedSlotSourceSign
import SBM.SelectedFrozenGoodEvent

open MeasureTheory ProbabilityTheory Set Filter Finset
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionInitialScreens
open SBM.SelectionScreenInitialEnvelope SBM.SelectionPacking SBM.SelectionInitialLocalization

namespace SBM.RegularizedFiniteReplayHistory

open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

set_option maxHeartbeats 3600000 in
/-- The archive's initial event for the two frozen replay branches.
Its inputs are the actual terminal signed gains and prefix bound. -/
theorem frozen_canonical_initial_event
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (hη : 0 ≤ η) (hD : 0 < D) (hw₀ : ∀ x, 0 ≤ w x) (hwR : ∀ x, 2 < |x| → w x = 0)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (VPlus VMinus : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η
      (BoundedPredictableField.freeHeat f hf hBf))
    (i : Fin n) {N : ℕ} {α β c B cutoff : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 8)
    (hc : 0 < c) (hB : 0 ≤ B)
    (hInitPlus : ∀ x, ∀ᵐ ω ∂auxiliaryMeasure P (fairSigns n), VPlus.field ω 0 x = f x)
    (hInitMinus : ∀ x, ∀ᵐ ω ∂auxiliaryMeasure P (fairSigns n), VMinus.field ω 0 x = f x)
    (hField : ∀ t > 0, ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      VPlus.field z t x = (H.state (forceSign (auxiliarySnd z) i true) (i.val + 1)).field (auxiliaryFst z) t x ∧
      VMinus.field z t x = (H.state (forceSign (auxiliarySnd z) i false) (i.val + 1)).field (auxiliaryFst z) t x)
    (hControl : ∀ z t x, 0 < t →
      VPlus.control z t x = (H.state (forceSign (auxiliarySnd z) i true) (i.val + 1)).control (auxiliaryFst z) t x ∧
      VMinus.control z t x = (H.state (forceSign (auxiliarySnd z) i false) (i.val + 1)).control (auxiliaryFst z) t x)
    (hIPlus : Integrable (fun z => VPlus.source z.1 z.2.1 z.2.2)
      ((auxiliaryMeasure P (fairSigns n)).prod intensity))
    (hIMinus : Integrable (fun z => VMinus.source z.1 z.2.1 z.2.2)
      ((auxiliaryMeasure P (fairSigns n)).prod intensity)) :
    let s := sourceGridClock m i
    let t := s + m
    let Q := auxiliaryMeasure P (fairSigns n)
    let μ := (fairSigns n).prod P
    let F' := F.withAuxiliary (fairSigns n)
    let Ω' := AuxiliarySample P (fairSigns n)
    let q (e : Signs n) := proposal i (H.state e i)
    let E := {z : Ω' | auxiliaryFst z ∈ (q (auxiliarySnd z)).selected}
    let X (z : Ω') := (q (auxiliarySnd z)).center (auxiliaryFst z)
    let gate (b : Bool) := {z : Signs n × Ω | z.2 ∈ (q (forceSign z.1 i b)).selected}
    let Y (z : Ω') := prefixScreen N (fun j => fieldDyadicScreen α (X z) j (VMinus.field z t))
    let Z (z : Signs n × Ω) := prefixScreen N (fun j =>
      fieldDyadicScreen α ((q (forceSign z.1 i false)).center z.2) j ((U (forceSign z.1 i false)).field z.2 t))
    let M (z : Ω') := ∫ x, VPlus.field z t x - VMinus.field z t x
    let T (z : Ω') := (∫ x, (VPlus.field z t x - VMinus.field z t x) *
      gapWeight (β/2) (4*m) (X z) x) / m
    0 < s → Q E ≠ 0 →
    (∀ z r x, 0 < r → 0 ≤ VPlus.field z r x ∧ 0 ≤ VMinus.field z r x) →
    (∀ z r x, r ∈ Icc s t → VMinus.field z r x ≤ VPlus.field z r x) →
    (∀ x, (fun z => VPlus.field z s x) =ᵐ[Q] fun z => VMinus.field z s x) →
    (∀ r ∈ Icc s t, ∀ e : Signs n, ∀ᵐ z ∂P,
      signValue (e i) * (∫ v in s..r, ∫ x, (U e).source z v x) ∈ Icc (0 : ℝ) m) →
    (∀ b : Bool, c * m * μ.real (gate b) ≤
      signValue b * ∫ z in gate b, (∫ r in s..t, ∫ x, (U (forceSign z.1 i b)).source z.2 r x) ∂μ) →
    Integrable Z μ[|gate false] → (∫ z, Z z ∂μ[|gate false]) ≤ B →
    4 * (2 * Real.exp β * localizationConstant β + 1) / ((2*c/2)^2 / 12) ≤ cutoff →
    4 * (B + 1) / ((2*c/2)^2 / 12) ≤ cutoff →
    let G := E ∩ {z | c*m ≤ M z ∧ M z ≤ cutoff*m ∧ T z ≤ cutoff ∧ Y z ≤ cutoff}
    MeasurableSet[F'.filtration t] G ∧ (((2*c)^2/96) * Q.real E ≤ Q.real G) ∧
      (∀ᵐ z ∂Q[|E], Integrable (fun x => (VPlus.field z t x - VMinus.field z t x) *
        gapWeight (β/2) (4*m) (X z) x)) := by
  intro s t Q μ F' Ω' q E X gate Y Z M T hs hEP hPos hOrd hStart hBound hGain hZi hZBound hCutT hCutY G
  have hst : s ≤ t := le_add_of_nonneg_right hm.le
  have ht : 0 < t := hs.trans_le hst
  have hTau : t = sourceGridClock m (i.val+1) := rfl
  have hE : MeasurableSet[F'.filtration s] E := by
    simpa only [E,q,H.forced_proposal_eq_current] using H.forced_gate_measurable i true
  have hX : Measurable[F'.filtration s] X := H.selected_center_measurable i
  have hPosPlus : ∀ r ∈ Ioc 0 t, ∀ x, ∀ᵐ z ∂Q, 0 ≤ VPlus.field z r x :=
    fun r hr x => ae_of_all _ fun z => (hPos z r x hr.1).1
  have hPosMinus : ∀ r ∈ Ioc 0 t, ∀ x, ∀ᵐ z ∂Q, 0 ≤ VMinus.field z r x :=
    fun r hr x => ae_of_all _ fun z => (hPos z r x hr.1).2
  have hOrder : ∀ r ∈ Icc s t, ∀ᵐ z ∂Q, ∀ᵐ x : ℝ, VMinus.field z r x ≤ VPlus.field z r x :=
    fun r hr => ae_of_all _ fun z => ae_of_all _ fun x => hOrd z r x hr
  let L (z : Ω' × SpaceTime) := VPlus.source z.1 z.2.1 z.2.2 - VMinus.source z.1 z.2.1 z.2.2
  have hSide (z : Ω') (r : ℝ) (hr : r ∈ Ioc s t) (x : ℝ) :
      0 ≤ L (z,r,x) ∧ (2*Real.sqrt m < |x-X z| → L (z,r,x) = 0) :=
    H.frozen_source_difference_nonneg_and_support hD hw₀ VPlus VMinus i hControl hwR z hr x
  have hRange (r : ℝ) (hr : r ∈ Icc s t) : ∀ᵐ z ∂Q,
      0 ≤ (∫ a in s..r, ∫ x, L (z,a,x)) ∧ (∫ a in s..r, ∫ x, L (z,a,x)) ≤ 2*m :=
    H.frozen_gap_source_range VPlus VMinus i hField hControl hIPlus hIMinus hr (hBound r hr)
  have hQ : Q[|E] ≪ Q := cond_absolutelyContinuous
  let Λ := (volume.restrict (Ioc s t)).prod (volume : Measure ℝ)
  have hTime : ∀ᵐ z ∂(Q[|E]).prod Λ, z.2.1 ∈ Ioc s t :=
    (Measure.ae_prod_iff_ae_ae ((measurable_fst.comp measurable_snd) measurableSet_Ioc)).2
      (ae_of_all _ fun _ => (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => ae_of_all _ fun _ => hr))
  have hSupp : ∀ᵐ z ∂(Q[|E]).prod Λ, 2 * Real.sqrt m < |z.2.2-X z.1| → L z = 0 :=
    hTime.mono fun z hz => (hSide z.1 z.2.1 hz z.2.2).2
  have hΛ : Λ ≤ intensity := slabIntensity_le hs.le
  have hVar : ∀ᵐ z ∂Q[|E], (∫ p in Ioc s t ×ˢ (univ : Set ℝ), |L (z,p)| ∂intensity) ≤ 2*m := by
    have hI := hIPlus.sub hIMinus
    have hIt : ∀ᵐ z ∂Q[|E], Integrable (fun p => L (z,p)) Λ :=
      hQ.ae_le (hI.prod_right_ae.mono fun _ h => h.mono_measure hΛ)
    filter_upwards [hIt,hQ.ae_le (hRange t ⟨hst,le_rfl⟩)] with z hz hR
    change (∫ p in Ioc s t ×ˢ (univ : Set ℝ), |L (z,p)| ∂intensity) ≤ 2*m
    rw [intensity_restrict_interval hs.le]
    have he : (∫ p, |L (z,p)| ∂Λ) = ∫ p, L (z,p) ∂Λ := by
      apply integral_congr_ae
      have hTime' : ∀ᵐ p ∂Λ, p.1 ∈ Ioc s t :=
        (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => ae_of_all _ fun _ => hr)
      exact hTime'.mono fun p hp => abs_of_nonneg ((hSide z p.1 hp p.2).1)
    rw [he, integral_prod _ hz, ← intervalIntegral.integral_of_le hst]
    exact hR.2
  have hX_t := hX.mono (F'.filtration.mono hst) le_rfl
  have hField_t := F'.measurable_predictable_section VMinus.field_predictable t
  have hV : Measurable[F'.filtration t] Y := by
    letI : MeasurableSpace Ω' := F'.filtration t
    exact measurable_fieldDyadicPrefix N α hX_t hField_t
  have hY₀ : 0 ≤ᵐ[Q[|E]] Y := ae_of_all _ fun z => by
    have h0 : 0 ≤ fieldDyadicScreen α (X z) 0 (VMinus.field z t) :=
      integral_nonneg fun x => mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _)) (Real.exp_nonneg _))
        (hPos z t x ht).2
    refine h0.trans ?_
    simpa only [Y, prefixScreen, Nat.zero_add,sum_range_one,Nat.cast_zero,zero_add,div_one] using
      (Finset.le_sup' (f := fun k => (∑ j ∈ range (k+1), fieldDyadicScreen α (X z) j
        (VMinus.field z t)) / ((k : ℝ) + 1)) (show 0 ∈ range (N+1) from by simp))
  have hY := H.frozen_selected_prefix_moment VMinus i false N α
    (fun t ht x => (hField t ht x).mono fun _ h => h.2) ht hTau.le hZi
  have hMean := H.frozen_selected_source_gain VPlus VMinus i hField hControl hIPlus hIMinus hEP hGain
  let Plus := VPlus.prescribedMildOn (T := t) hf hBf hInitPlus
  let Minus := VMinus.prescribedMildOn (T := t) hf hBf hInitMinus
  have hb := predictable_regularizedDriftSource η _ _ VPlus.control_predictable VPlus.field_predictable
  have hm' := predictable_regularizedDriftSource η _ _ VMinus.control_predictable VMinus.field_predictable
  have hAgree : ∀ᵐ z ∂Q[|E], ∀ᵐ x : ℝ, VPlus.field z s x = VMinus.field z s x := by
    have he : MeasurableSet {p : Ω' × ℝ | VPlus.field p.1 s p.2 = VMinus.field p.1 s p.2} :=
      measurableSet_eq_fun
        ((F'.measurable_predictable_section VPlus.field_predictable s).mono
          (sup_le_sup (MeasurableSpace.comap_mono (F'.filtration.le s)) le_rfl) le_rfl)
        ((F'.measurable_predictable_section VMinus.field_predictable s).mono
          (sup_le_sup (MeasurableSpace.comap_mono (F'.filtration.le s)) le_rfl) le_rfl)
    exact hQ.ae_le ((Measure.ae_ae_comm (μ := Q) (ν := volume) he).2 (ae_of_all _ hStart))
  have hResult := Plus.selected_frozen_good_event hη hs hm hf hfI Minus hb hm' hIPlus hIMinus
    hPosPlus hPosMinus hOrder hE hEP hβ₀ hβ (mul_pos (by norm_num) hc) hB hX
    (fun z => (q (auxiliarySnd z)).center_bound (auxiliaryFst z)) hV hY.2.1 hY₀
    (hY.2.2.trans_le hZBound) hCutT hCutY hAgree (fun r hr => hQ.ae_le (hRange r hr)) hMean hSupp hVar
  have hc' : (2*c)/2 = c := by ring
  simpa only [G,M,T,Y,L,hc'] using hResult

end SBM.RegularizedFiniteReplayHistory
