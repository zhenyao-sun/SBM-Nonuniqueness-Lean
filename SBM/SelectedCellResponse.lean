import SBM.FrozenCenterCellGrowth
import SBM.TerminalPositiveLaterResponse
import SBM.PositiveResponseWindow

open Filter MeasureTheory ProbabilityTheory Set
open SBM.SelectionInitialScreens SBM.SelectionInitialLocalization SBM.SelectionInteriorCutoff

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Response on each nonnull start cell, with constants and an
observation window that can be fixed before the mesh and replay. -/
def SelectedCellResponse (W : WhiteNoise F) (b α β θ κ low high Ls c ξ delay : ℝ) : Prop :=
  ∀ {η a Rbox : ℝ}, 0 ≤ η → 0 < a → ∀ (N : ℕ), 0 < N →
  let m := frozenGrowthScale N N
  let T := a+1-m
  m < delay → η/Real.sqrt m ≤ ξ →
  ∀ {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (R : TerminalFourFieldResponse W η a T f U V) {Hbox : ℝ},
    a ≤ Hbox →
    (∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-Rbox) Rbox → U.control ω r x = 0) →
    (∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-Rbox) Rbox → V.control ω r x = 0) →
    (∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Rbox) Rbox → R.plus.control ω r x = 0) →
    (∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Rbox) Rbox → R.minus.control ω r x = 0) →
    (∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x) →
    (∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x) →
    (∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ R.plus.field ω r x) →
    (∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ R.minus.field ω r x) →
    (∀ r ∈ Icc a T, ∀ ω x, V.field ω r x ≤ U.field ω r x) →
    ∀ {E : Set Ω}, MeasurableSet[F.filtration a] E → P E ≠ 0 →
    ∀ (X : Ω → ℝ) (center : ℝ),
    let Z (ω : Ω) (r x : ℝ) := U.field ω r x - V.field ω r x
    let j (ω : Ω) (r x : ℝ) := regularizedCoeff η (U.field ω r x) - regularizedCoeff η (V.field ω r x)
    (∀ᵐ ω ∂P, ω ∈ E →
      |X ω-center| ≤ Real.sqrt m ∧ (∫ x, Z ω a x) ∈ Icc (low*m) (high*m) ∧
      Integrable (fun x => Z ω a x * gapWeight (2*b) m (X ω) x) ∧
      (∫ x, Z ω a x * gapWeight (2*b) m (X ω) x) ≤ high*m ∧
      prefixScreen N (fun k => fieldDyadicScreen α (X ω) k (V.field ω a)) ≤ high) →
    (∀ᵐ ω ∂P, ω ∈ E →
      (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |R.source ω p.1 p.2| ∂intensity) ≤ Ls ∧
      ∀ r ∈ Icc a T, ∀ k ∈ ({2,4} : Set ℝ),
        (∫ p in Ioc a r ×ˢ {x : ℝ | |x-center| ≤ k*(m+(r-a))^θ}, |R.source ω p.1 p.2| ∂intensity) ≤
          Ls*(m+(r-a))^(θ*β)) →
    ∃ S : FrozenSelectedGrowthStop W a T m κ c low high j Z,
      S.event ⊆ E ∧ S.event =ᵐ[P] E ∧
      ∀ s ∈ Icc delay (2*delay),
        let t := a+s
        low*m/2 ≤ (∫ ω in {ω | t < S.τ ω}, (∫ x,
          movingCutoff interiorCutoffProfile m θ (t-a) (x-center) *
            (R.plus.field ω t x-R.minus.field ω t x)) ∂P[|S.event]) ∧
        (P[|S.event]).real {ω | t < S.τ ω} ≤ (high/(c*delay^(1+κ)))*m

set_option maxHeartbeats 4300000 in
theorem exists_selected_cell_response
    {b α β θ κ low high Ls : ℝ} (hb : 0 < b) (hα : 0 ≤ α)
    (hα' : 2*α*(1+2*(3/16)) ≤ 3/16) (hθ : 0 ≤ θ) (hθ' : 2*θ < 1)
    (hκ : 0 < κ) (hκ' : κ < 1) (hPow : 0 < θ*β-(1+κ))
    (hLow : 0 < low) (hHigh : 0 < high) (hLs : 0 ≤ Ls) :
    ∃ c ξ delay : ℝ, 0 < c ∧ 0 < ξ ∧ 0 < delay ∧ delay < 1/3 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : StochasticBasis Ω P} (W : WhiteNoise F),
        SelectedCellResponse W b α β θ κ low high Ls c ξ delay := by
  obtain ⟨c,ξ,hc,hξ,hGrowth⟩ := exists_frozen_center_cell_growth_stop
    hκ hb hα hα' hLow hHigh
  obtain ⟨Cgen,hCgen,hTest⟩ := exists_centered_moving_interior_test_family
  have hγ : 0 < 1-2*θ := sub_pos.mpr hθ'
  obtain ⟨n,hn⟩ := exists_nat_ge (θ*β/(1-2*θ))
  have hn' : θ*β ≤ (1-2*θ)*n := ((div_le_iff₀ hγ).1 hn).trans_eq (mul_comm _ _)
  let L := Real.exp (2*b)*high/low
  let B := L+Real.sqrt 2
  let α' := min (b/4) (1/16)/4
  let Lmass := 2*Ls + (2*Real.sqrt (2/c)/(1-κ))^2
  let C₁ := (1+Real.sqrt 2)*Ls
  let C₂ := Real.sqrt (2/c)*(Real.sqrt Lmass*(Real.sqrt B+Real.sqrt 2))
  let Lann := C₁ + (C₁+C₂/((1-κ)/2))*((n.factorial : ℝ)/(min (α'/2) (1/64))^n)
  let K := Ls*2^(1+κ)/(c*(1-(1/2 : ℝ)^(θ*β-(1+κ)))) +
      Cgen*Lann/(c*(θ*β-(1+κ)))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨delay,hDelay,hSmall,hWindow⟩ := exists_positive_response_window (low := low) (high := high)
    (K := K) hb hθ' hPow hL
  refine ⟨c,ξ,delay,hc,hξ,hDelay,hSmall,?_⟩
  intro Ω mΩ P _ F W η a Rbox hη ha N hN m T hmDelay hηm f hf hfI Bf hBf U V R Hbox hBox
    hPU hPV hTP hTM hPosU hPosV hPosP hPosM hOrd E hE hEP X center Z j hGood hSrc
  obtain ⟨S,hSub,hAe,hGauss⟩ := hGrowth hη ha N hN hηm hf hfI hBf U V
    (fun _ => R.frozenPlus_mild.initial _) (fun _ => R.frozenMinus_mild.initial _)
    hPU hPV hPosU hPosV hOrd hE hEP X center hGood
  have hm : 0 < m := frozenGrowthScale_pos N N
  have hOn : ∀ᵐ ω ∂S.tilted, ω ∈ S.event := ae_cond_mem (F.filtration.le a _ S.event_measurable)
  have hBud : ∀ᵐ ω ∂S.tilted,
      (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |R.source ω p.1 p.2| ∂intensity) ≤ Ls ∧
      ∀ r ∈ Icc a T, ∀ k ∈ ({2,4} : Set ℝ),
        (∫ p in Ioc a r ×ˢ {x : ℝ | |x-center| ≤ k*(m+(r-a))^θ}, |R.source ω p.1 p.2| ∂intensity) ≤
          Ls*(m+(r-a))^(θ*β) := by
    filter_upwards [S.tilted_absolutelyContinuous.ae_le hSrc,hOn] with ω hw he
    exact hw (hSub he)
  refine ⟨S,hSub,hAe,fun s hs => ?_⟩
  let t := a+s
  have ht : t ∈ Ioo a T := by
    dsimp only [t,T]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have haT : a ≤ T := ht.1.le.trans ht.2.le
  have hTime : m+(T-a) ≤ 1 := by dsimp only [T]; linarith
  have hWindow' := hWindow m s hm hmDelay hs.1 hs.2
  have htEa : t-a = s := by dsimp only [t]; ring
  refine ⟨?_,S.survival_probability_le (Ioo_subset_Icc_self ht) hDelay (by rw [htEa]; exact hs.1)
    hm hLow hHigh.le hc (by linarith)⟩
  apply R.selected_later_response hη ha haT hf hfI hBf hBox hPU hPV hTP hTM hPosU hPosV hPosP hPosM hOrd
    hm hθ hθ'.le hκ' (by linarith) hPow hc hLow hHigh hTime S hb hL hLs hCgen hTest n hn'
    hGauss (hBud.mono fun _ h => h.1) (hBud.mono fun _ h => h.2) t ht
  simpa only [htEa, B, α', Lmass,C₁,C₂,Lann,K] using hWindow'

end SBM
