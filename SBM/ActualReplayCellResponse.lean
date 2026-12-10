import SBM.ChronologicalCellResponseSum
import SBM.SelectedCellResponse

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionInitialScreens
open SBM.SelectionInitialLocalization SBM.SelectionInteriorCutoff

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)

local notation "d" => BoundedPredictableField.freeHeat f hf.continuous.measurable hBf
local notation "F'" => F.withAuxiliary (fairSigns n)
local notation "W'" => W.withAuxiliary (fairSigns n)
local notation "Q" => auxiliaryMeasure P (fairSigns n)
local notation "Ω'" => AuxiliarySample P (fairSigns n)
local notation "d'" => BoundedPredictableField.freeHeat (F := F') f hf.continuous.measurable hBf

set_option maxHeartbeats 4300000 in
/-- Integrate the actual local response over a finite center partition.
Both tested terminal fields and the two frozen fields come from the
same chronological history. -/
theorem actual_frozen_cells_response
    {proposal : ∀ j, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m j) RX}
    {U : Signs n → RegularizedReplayState W η d}
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (hη : 0 < η) (hfI : Integrable f) (i : Fin n) (N : ℕ) (hN : 0 < N)
    (hmN : m = frozenGrowthScale N N) {a T : ℝ}
    (ha : 0 < a) (haEq : a = sourceGridClock m (i.val+1)) (hT : T = a+1-m)
    {b α γ β θ κ low high Ls c ξ delay : ℝ}
    (hReg : η/Real.sqrt m ≤ ξ) (hDelay : 0 < delay) (hSmall : delay < 1/3) (hmDelay : m < delay)
    (hRead : γ = 16*b)
    (hProtocol : SelectedCellResponse W' b α β θ κ low high Ls c ξ delay)
    (VPlus VMinus : RegularizedReplayState W' η d')
    (hInit : ∀ z x, VPlus.field z 0 x = f x ∧ VMinus.field z 0 x = f x)
    (hF : ∀ r > 0, ∀ x, ∀ᵐ z ∂Q,
      VPlus.field z r x = H.frozenField i true z.2 z.1 r x ∧
      VMinus.field z r x = H.frozenField i false z.2 z.1 r x)
    (hC : ∀ (z : Ω') r x, 0 < r →
      VPlus.control z r x = (H.state (forceSign z.2 i true) (i.val+1)).control z.1 r x ∧
      VMinus.control z r x = (H.state (forceSign z.2 i false) (i.val+1)).control z.1 r x)
    (hNonneg : ∀ z r x, 0 < r → 0 ≤ VPlus.field z r x ∧ 0 ≤ VMinus.field z r x)
    (hOrd : ∀ r ∈ Icc a T, ∀ z x, VMinus.field z r x ≤ VPlus.field z r x)
    (hPos : ∀ e r, 0 < r → ∀ x, ∀ᵐ ω ∂P, 0 ≤ (U e).field ω r x)
    {Rbox Hbox : ℝ} (hBox : a ≤ Hbox)
    (hVP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-Rbox) Rbox → VPlus.control z r x = 0)
    (hVM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-Rbox) Rbox → VMinus.control z r x = 0)
    (hTerm : ∀ e ω r x, 0 < r → (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Rbox) Rbox → (U e).control ω r x = 0)
    {Y : ℝ → ℝ} (hY : Measurable Y) (hFin : (Y '' Icc (-RX) RX).Finite)
    (hNear : ∀ x ∈ Icc (-RX) RX, |x-Y x| ≤ Real.sqrt m) :
    let read (z : Ω') : Signs n × Ω := (z.2,z.1)
    let μ := (fairSigns n).prod P
    let X (z : Ω') := H.frozenCenter i (read z)
    let M (z : Ω') := ∫ x, VPlus.field z a x-VMinus.field z a x
    let Tgap (z : Ω') := ∫ x, (VPlus.field z a x-VMinus.field z a x)*gapWeight (γ/2) (4*m) (X z) x
    let Yscreen (z : Ω') := prefixScreen N (fun j => fieldDyadicScreen α (X z) j (VMinus.field z a))
    let G := {z : Ω' | z.1 ∈ (proposal i (H.state z.2 i)).selected ∧
      M z ∈ Icc (low*m) (high*m) ∧ Tgap z/m ≤ high ∧ Yscreen z ≤ high}
    let good := H.frozenGoodScreen i N α γ low high
    MeasurableSet[(F').filtration a] G →
    (∀ᵐ z ∂Q, z ∈ G → Integrable (fun x => (VPlus.field z a x-VMinus.field z a x) *
      gapWeight (γ/2) (4*m) (X z) x)) →
    ∀ (hBudget : ∀ᵐ z ∂Q, z ∈ G →
      let Src (r x : ℝ) := max (-(U (forceSign z.2 i true)).source z.1 r x) 0 +
        max ((U (forceSign z.2 i false)).source z.1 r x) 0
      (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |Src p.1 p.2| ∂intensity) ≤ Ls ∧
      ∀ r ∈ Icc a T, ∀ k ∈ ({2,4} : Set ℝ),
        (∫ p in Ioc a r ×ˢ {x : ℝ | |x-Y (X z)| ≤ k*(m+(r-a))^θ}, |Src p.1 p.2| ∂intensity) ≤
          Ls*(m+(r-a))^(θ*β)),
      (∀ z r x, a < r → VPlus.control z r x = 0 ∧ VMinus.control z r x = 0) →
      (Q).real G = μ.real good ∧ ∀ s ∈ Icc delay (2*delay),
        let t := a+s
        (low*m/2)*μ.real good ≤
          (∫ p, (∫ x : ℝ, H.frozenResponseTest i N α γ low high c κ θ Y p t x *
            ((U (forceSign p.1 i true)).field p.2 t x-(U (forceSign p.1 i false)).field p.2 t x)) ∂μ) ∧
        μ.real {p | H.frozenResponseGate i N α γ low high c κ p t} ≤
          ((high/(c*delay^(1+κ)))*m)*μ.real good := by
  subst m
  subst T
  let m := frozenGrowthScale N N
  let T := a+1-m
  have hT : T = a+1-m := rfl
  intro read μ X M Tgap Yscreen G good hGood hIntegrable hBudget hNo
  have haT : a ≤ T := by rw [hT]; linarith
  have htReady (s : ℝ) (hs : s ∈ Icc delay (2*delay)) : a+s ∈ Ioo a T := by
    rw [hT]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let V (b : Bool) := if b then VPlus else VMinus
  have hVF (b : Bool) (r : ℝ) (hr : 0 < r) (x : ℝ) : ∀ᵐ z ∂Q,
      (V b).field z r x = H.frozenField i b z.2 z.1 r x := by
    cases b
    · exact (hF r hr x).mono fun _ h => h.2
    · exact (hF r hr x).mono fun _ h => h.1
  have hVC (b : Bool) (z : Ω') (r x : ℝ) (hr : 0 < r) :
      (V b).control z r x = (H.state (forceSign z.2 i b) (i.val+1)).control z.1 r x := by
    cases b
    · exact (hC z r x hr).2
    · exact (hC z r x hr).1
  have hVInit (b : Bool) (z : Ω') (x : ℝ) : (V b).field z 0 x = f x := by
    cases b
    · exact (hInit z x).2
    · exact (hInit z x).1
  obtain ⟨R,hP,hM⟩ := H.exists_terminal_four_field_response hf hBf
    hη i ha haT haEq V hVInit hVF hVC
  change TerminalFourFieldResponse W' η a T f VPlus VMinus at R
  have hSP (z : Ω') (r x : ℝ) (hr : 0 < r)
      (hw : (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Rbox) Rbox) : R.plus.control z r x = 0 :=
    (hP z r x hr).2.trans (hTerm _ _ r x hr hw)
  have hSM (z : Ω') (r x : ℝ) (hr : 0 < r)
      (hw : (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Rbox) Rbox) : R.minus.control z r x = 0 :=
    (hM z r x hr).2.trans (hTerm _ _ r x hr hw)
  have hTermPos (r : ℝ) (hr : 0 < r) (x : ℝ) : ∀ᵐ z ∂Q,
      0 ≤ R.plus.field z r x ∧ 0 ≤ R.minus.field z r x := by
    have hh : ∀ᵐ ω ∂P, ∀ e : Signs n, 0 ≤ (U e).field ω r x := ae_all_iff.2 fun e => hPos e r hr x
    filter_upwards [(measurePreserving_auxiliary_fst (P := P) (ν := fairSigns n)).quasiMeasurePreserving.ae hh]
      with z hz
    rw [(hP z r x hr).1,(hM z r x hr).1]
    exact ⟨hz _,hz _⟩
  have hWEq (z : Ω') (x : ℝ) : gapWeight (2*b) m (X z) x = gapWeight (γ/2) (4*m) (X z) x := by
    rw [hRead]
    unfold gapWeight
    congr 1
    field_simp [hm.ne']
    ring
  have hAE : read ⁻¹' good =ᵐ[Q] G :=
    (H.frozenGoodScreen_ae_readout i N α γ low high VPlus VMinus haEq
      (fun x => (hF a ha x).mono fun _ h => h.1)
      (fun x => (hF a ha x).mono fun _ h => h.2)).mono fun _ h => propext h
  have hQmap : MeasurePreserving read Q μ := measurePreserving_auxiliary_signFirst n
  have hProbg : (Q).real G = μ.real good := congrArg ENNReal.toReal
    ((measure_congr hAE).symm.trans (hQmap.measure_preimage
      (H.frozenGoodScreen_measurable i N α γ low high).nullMeasurableSet))
  have haStart : sourceGridClock m i ≤ a := by
    rw [haEq]
    exact le_add_of_nonneg_right hm.le
  have hCenter : Measurable[(F').filtration a] (Y ∘ X) :=
    hY.comp ((H.selected_center_measurable i).mono ((F').filtration.mono haStart) le_rfl)
  have hAEsource (z : Ω') (r x : ℝ) (hr : a < r) :
      R.source z r x = max (-(U (forceSign z.2 i true)).source z.1 r x) 0 +
        max ((U (forceSign z.2 i false)).source z.1 r x) 0 := by
    rw [R.source_eq_of_frozen z r x (hNo z r x hr).1 (hNo z r x hr).2]
    simp only [RegularizedReplayState.source,regularizedDriftSource,(hP z r x (ha.trans hr)).1,
      (hP z r x (ha.trans hr)).2,(hM z r x (ha.trans hr)).1,(hM z r x (ha.trans hr)).2]
  have hIntEq (z : Ω') (r : ℝ) (B : Set ℝ) :
      (∫ p in Ioc a r ×ˢ B, |R.source z p.1 p.2| ∂intensity) =
      ∫ p in Ioc a r ×ˢ B,
        |max (-(U (forceSign z.2 i true)).source z.1 p.1 p.2) 0 +
          max ((U (forceSign z.2 i false)).source z.1 p.1 p.2) 0| ∂intensity := by
    apply integral_congr_ae
    have hTime : ∀ᵐ p ∂intensity.restrict (Ioc a r ×ˢ B), p.1 ∈ Ioc a r :=
      (ae_restrict_mem (μ := intensity) (measurable_fst measurableSet_Ioc)).filter_mono
        (ae_mono (Measure.restrict_mono (fun v (hv : v ∈ Ioc a r ×ˢ B) => hv.1) le_rfl))
    filter_upwards [hTime] with p hp
    rw [hAEsource z p.1 p.2 hp.1]
  refine ⟨hProbg,fun s hs => ?_⟩
  let t := a+s
  have ht := htReady s hs
  have ht₀ : 0 < t := ha.trans ht.1
  apply H.response_cells_to_raw_test i N α γ low high c κ θ hY hFin haEq ⟨ht.1.le,ht.2⟩
    VPlus VMinus R (fun r hr x => (hF r (ha.trans_le hr.1) x).mono fun _ h => h.1)
    (fun r hr x => (hF r (ha.trans_le hr.1) x).mono fun _ h => h.2)
    (fun z x => (hP z t x ht₀).1) (fun z x => (hM z t x ht₀).1)
  · intro y _
    let test : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    let χ (x : ℝ) := movingCutoff interiorCutoffProfile m θ (t-a) (x-y)
    have hχ : Measurable χ := test.continuous.measurable.comp
      ((measurable_id.sub_const y).div_const ((m+(t-a))^θ))
    have h1 := (R.plus_mild.integrable_and_integral_spatial_field ht₀ ht.2.le hf.continuous.measurable hfI
      R.plus.source_predictable (R.plus.integrableSource_of_support hη.le hSP).1
      (fun x => (hTermPos t ht₀ x).mono fun _ h => h.1)).1
    have h2 := (R.minus_mild.integrable_and_integral_spatial_field ht₀ ht.2.le hf.continuous.measurable hfI
      R.minus.source_predictable (R.minus.integrableSource_of_support hη.le hSM).1
      (fun x => (hTermPos t ht₀ x).mono fun _ h => h.2)).1
    exact ((h1.sub h2).bdd_mul (hχ.comp measurable_snd).aestronglyMeasurable
      ⟨1,fun p => by
        change ‖χ p.2‖ ≤ 1
        have h := moving_interior_cutoff_bounds m θ (t-a) (p.2-y)
        rw [Real.norm_of_nonneg h.1]
        exact h.2⟩).integral_prod_left
  · intro y hy hE
    let E := G ∩ {z | Y (X z) = y}
    let Eraw := read ⁻¹' good ∩ {z | Y (X z) = y}
    have hER : E =ᵐ[Q] Eraw := hAE.symm.mono fun z h => propext (and_congr_left' (Iff.of_eq h))
    have hEP : Q E ≠ 0 := fun he => hE ((measure_congr hER).symm.trans he)
    have hEm : MeasurableSet[(F').filtration a] E := hGood.inter (hCenter (measurableSet_singleton y))
    have hYe (z : Ω') (hz : z ∈ E) : Y (X z) = y := hz.2
    have hXY (z : Ω') (hz : z ∈ E) : |X z-y| ≤ Real.sqrt m := by
      rw [← hYe z hz]
      exact hNear _ (abs_le.mp ((proposal i (H.state z.2 i)).center_bound z.1))
    have hData : ∀ᵐ z ∂Q, z ∈ E →
        |X z-y| ≤ Real.sqrt m ∧ M z ∈ Icc (low*m) (high*m) ∧
        Integrable (fun x => (VPlus.field z a x-VMinus.field z a x)*gapWeight (2*b) m (X z) x) ∧
        (∫ x, (VPlus.field z a x-VMinus.field z a x)*gapWeight (2*b) m (X z) x) ≤ high*m ∧
        Yscreen z ≤ high := by
      filter_upwards [hIntegrable] with z hz hE'
      obtain ⟨_,hMass,hTgap,hScr⟩ := hE'.1
      simp only [hWEq]
      exact ⟨hXY z hE',hMass,hz hE'.1,(div_le_iff₀ hm).1 hTgap,hScr⟩
    have hSrc : ∀ᵐ z ∂Q, z ∈ E →
        (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |R.source z p.1 p.2| ∂intensity) ≤ Ls ∧
        ∀ r ∈ Icc a T, ∀ k ∈ ({2,4} : Set ℝ),
          (∫ p in Ioc a r ×ˢ {x : ℝ | |x-y| ≤ k*(m+(r-a))^θ}, |R.source z p.1 p.2| ∂intensity) ≤
            Ls*(m+(r-a))^(θ*β) := by
      filter_upwards [hBudget] with z hz hE'
      obtain ⟨hg,hl⟩ := hz hE'.1
      refine ⟨(hIntEq z T univ).trans_le hg,fun r hr k hk => ?_⟩
      rw [hIntEq,← hYe z hE']
      exact hl r hr k hk
    have hActivate := hProtocol (Rbox := Rbox) hη.le ha N hN
    obtain ⟨S,_,hS,hBoth⟩ := hActivate hmDelay hReg hf.continuous.measurable hfI hBf VPlus VMinus R
      hBox hVP hVM hSP hSM (fun z r x hr => (hNonneg z r x hr.1).1) (fun z r x hr => (hNonneg z r x hr.1).2)
      (fun r hr x => (hTermPos r hr.1 x).mono fun _ h => h.1)
      (fun r hr x => (hTermPos r hr.1 x).mono fun _ h => h.2)
      hOrd hEm hEP X y hData hSrc
    exact ⟨_,S,hS.trans hER,(hBoth s hs).1,(hBoth s hs).2⟩

end SBM.RegularizedFiniteReplayHistory
