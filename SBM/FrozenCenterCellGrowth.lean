import SBM.FrozenCenteredScreens
import SBM.FrozenSelectedStopEstimates

open Filter Set MeasureTheory ProbabilityTheory
open SBM.SelectionInitialScreens SBM.SelectionInitialLocalization SBM.SelectionPacking

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 3600000 in
/-- The actual good initial event, restricted to a fixed center cell,
gives the frozen growth stop and its normalized Gaussian moment. -/
theorem exists_frozen_center_cell_growth_stop
    {κ b α low high : ℝ} (hκ : 0 < κ) (hb : 0 < b) (hα : 0 ≤ α)
    (hα' : 2*α*(1+2*(3/16)) ≤ 3/16) (hLow : 0 < low) (hHigh : 0 < high) :
    ∃ c ξ : ℝ, 0 < c ∧ 0 < ξ ∧
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : StochasticBasis Ω P} {W : WhiteNoise F},
    ∀ {η a R : ℝ}, 0 ≤ η → 0 < a →
    ∀ (N : ℕ), 0 < N →
    let m := frozenGrowthScale N N
    let T := a+1-m
    η/Real.sqrt m ≤ ξ →
    ∀ {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
      {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
      (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf)),
      (∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x) →
      (∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x) →
      (∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-R) R → U.control ω r x = 0) →
      (∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-R) R → V.control ω r x = 0) →
      (∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x) →
      (∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x) →
      (∀ r ∈ Icc a T, ∀ ω x, V.field ω r x ≤ U.field ω r x) →
      ∀ {E : Set Ω}, MeasurableSet[F.filtration a] E → P E ≠ 0 →
      ∀ (X : Ω → ℝ) (center : ℝ),
      let Z (ω : Ω) (r x : ℝ) := U.field ω r x - V.field ω r x
      let j (ω : Ω) (r x : ℝ) := regularizedCoeff η (U.field ω r x) - regularizedCoeff η (V.field ω r x)
      let L := Real.exp (2*b)*high/low
      (∀ᵐ ω ∂P, ω ∈ E →
        |X ω-center| ≤ Real.sqrt m ∧ (∫ x, Z ω a x) ∈ Icc (low*m) (high*m) ∧
        Integrable (fun x => Z ω a x * gapWeight (2*b) m (X ω) x) ∧
        (∫ x, Z ω a x * gapWeight (2*b) m (X ω) x) ≤ high*m ∧
        prefixScreen N (fun j => fieldDyadicScreen α (X ω) j (V.field ω a)) ≤ high) →
      ∃ S : FrozenSelectedGrowthStop W a T m κ c low high j Z,
        S.event ⊆ E ∧ S.event =ᵐ[P] E ∧
        ∀ᵐ ω ∂S.tilted,
          Integrable (gapWeight b m center) (normalizedGapMeasure (fun ω x => Z ω a x) S.event ω) ∧
          (∫ x, gapWeight b m center x ∂normalizedGapMeasure (fun ω x => Z ω a x) S.event ω) ≤ L := by
  let L := Real.exp (2*b)*high/low
  let C := 2*L/b^2
  let B := Real.exp (2*α)*high
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨c,ξ,hc,hξ,hGrowth⟩ := exists_frozen_selected_growth_stop hκ
    (show 0 ≤ B by dsimp [B]; positivity) (show 0 ≤ C by dsimp [C]; positivity) hLow hHigh
  refine ⟨c,ξ,hc,hξ,?_⟩
  intro Ω mΩ P _ F W η a R hη ha N hN m T hηm f hf hfI Bf hBf U V hU₀ hV₀ hU hV hPosU hPosV hOrd
    E hE hEP X center Z j L' hGood
  have hm : 0 < m := frozenGrowthScale_pos N N
  have haT : a ≤ T := by
    have hm₁ : m ≤ 1 := by
      simpa [m,frozenGrowthScale] using frozenGrowthScale_antitone N (Nat.zero_le N)
    dsimp only [T]
    linarith
  have hVmass := V.integrable_spatial_field hη hf hfI hBf ha hV (fun ω x => hPosV ω a x ⟨ha,haT⟩)
  have hUmass := U.integrable_spatial_field hη hf hfI hBf ha hU (fun ω x => hPosU ω a x ⟨ha,haT⟩)
  have hZmeas (ω : Ω) : Measurable (Z ω a) :=
    ((U.field_predictable.sub V.field_predictable).mono F.predictable_le le_rfl).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hZ₀ (ω : Ω) (x : ℝ) : 0 ≤ Z ω a x := sub_nonneg.mpr (hOrd a ⟨le_rfl,haT⟩ ω x)
  have hGauss : ∀ᵐ ω ∂P, ω ∈ E →
      Integrable (gapWeight b m center) (normalizedGapMeasure (fun ω x => Z ω a x) E ω) ∧
      (∫ x, gapWeight b m center x ∂normalizedGapMeasure (fun ω x => Z ω a x) E ω) ≤ L := by
    filter_upwards [hGood,hUmass.prod_right_ae,hVmass.prod_right_ae] with ω hω hu hv he
    obtain ⟨hc',hMass,hw,hB',_⟩ := hω he
    exact normalizedGap_gaussian_move_center_le he (hZmeas ω) (hu.sub hv) (hZ₀ ω)
      hm hb.le hLow hHigh.le hc' hMass.1 hw hB'
  have hQuartic : ∀ᵐ ω ∂P, ω ∈ E →
      Integrable (fun x => (x-center)^4) (normalizedGapMeasure (fun ω x => Z ω a x) E ω) ∧
      (∫ x, (x-center)^4 ∂normalizedGapMeasure (fun ω x => Z ω a x) E ω) ≤ C*m^2 := by
    filter_upwards [hGauss] with ω hω he
    exact normalizedGap_fourth_le_of_gaussian center hm hb (hω he).1 (hω he).2
  obtain ⟨S,hSub,hAe⟩ := hGrowth hη ha N hN hηm hf hfI hBf U V hU₀ hV₀ hU hV hPosU hPosV hOrd
    hE hEP center (hGood.mono fun _ hω hw => (hω hw).2.1) hQuartic (fun n hn => by
      filter_upwards [hGood,hVmass.prod_right_ae] with ω hω hv he
      exact centered_frozen_heat_screen_prefix a center (X ω) N hα hα' (hω he).1 hv
        (fun x => hPosV ω a x ⟨ha,haT⟩) ((hω he).2.2.2.2) n hn)
  refine ⟨S,hSub,hAe,?_⟩
  have hOn : ∀ᵐ ω ∂S.tilted, ω ∈ S.event :=
    ae_cond_mem (F.filtration.le a _ S.event_measurable)
  filter_upwards [S.tilted_absolutelyContinuous.ae_le hGauss,hOn] with ω hw he
  simpa only [normalizedGapMeasure, he, hSub he, true_and] using hw (hSub he)

end SBM
