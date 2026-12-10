import SBM.RegularizedFrozenReplayDensity
import SBM.RegularizedFrozenPowerGrowth
import SBM.FrozenGrowthResponseStop

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Density, mass and stopping data realized by a frozen pair on its
original noise. The selected event is measurable at freeze, as are
both bounds on its starting mass. -/
structure FrozenSelectedGrowthStop (W : WhiteNoise F) (a T m κ c low high : ℝ)
    (j Z : Field Ω) where
  event : Set Ω
  event_measurable : MeasurableSet[F.filtration a] event
  event_nonzero : P event ≠ 0
  M : ℝ → Ω → ℝ
  A : ℝ → Ω → ℝ
  d : Ω → ℝ
  k : PredictableL2 F
  τ : Ω → ℝ
  continuous_mass : ∀ ω, Continuous (fun r => M r ω)
  measurable_mass : ∀ r ∈ Icc a T, Measurable[F.filtration r] (M r)
  joint_mass : Measurable (fun z : Ω × ℝ => M z.2 z.1)
  mass_version : ∀ r ∈ Icc a T, M r =ᵐ[P] fun ω => ∫ x, Z ω r x
  mass_start : ∀ ω ∈ event, M a ω ∈ Icc (low*m) (high*m)
  martingale : Martingale A F.filtration P
  nonnegative : ∀ r ω, 0 ≤ A r ω
  mean_one : (∫ ω, A T ω ∂P) = 1
  initial_density : ∀ ω, A a ω = 1
  stopped_history : ∀ r ∈ Icc a T, Measurable[(F.filtration r).prod (borel ℝ)]
    (fun z : Ω × ℝ => if z.2 ≤ r then A z.2 z.1 else 0)
  density_event : likelihoodMeasure P (A T) event = P event
  reciprocal : d = event.indicator (fun ω => (M a ω)⁻¹)
  reciprocal_measurable : StronglyMeasurable[F.filtration a] d
  reciprocal_bound : ∀ ω, ‖d ω‖ ≤ (low*m)⁻¹
  density_eq : ∀ r ∈ Icc a T, ∀ ω ∈ event, A r ω = d ω * M r ω
  integrand_eq : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun z => j z.1 z.2.1 z.2.2))
  walsh_eq : ∀ r ∈ Icc a T, A r =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k r ω
  stopping : IsStoppingTime F.filtration τ
  stopping_range : ∀ ω, τ ω ∈ Icc a T
  floor : ∀ ω ∈ event, ∀ r ∈ Icc a (τ ω), c * (m+(r-a))^(1+κ) ≤ M r ω
  cap : ∀ ω r, d ω ≠ 0 → r ∈ Icc a (τ ω) → (high*m)⁻¹*(c*m^(1+κ)) ≤ A r ω
  survival_iff : ∀ ω ∈ event, ∀ t ∈ Ico a T,
    t < τ ω ↔ ∀ r ∈ Icc a t, c * (m+(r-a))^(1+κ) < M r ω
  early_stop : ((likelihoodMeasure P (A T))[|event]) {ω | τ ω < T} ≤ ENNReal.ofReal (1/10)

set_option maxHeartbeats 3900000 in
/-- Uniform growth gives a common positive density cutoff and survival
probability for the actual frozen gap on any selected center cell. -/
theorem exists_frozen_selected_growth_stop
    {κ B C low high : ℝ} (hκ : 0 < κ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hLow : 0 < low) (hHigh : 0 < high) :
    ∃ c ξ : ℝ, 0 < c ∧ 0 < ξ ∧
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : StochasticBasis Ω P} {W : WhiteNoise F},
    ∀ {η a R : ℝ}, 0 ≤ η → 0 < a →
    ∀ (N : ℕ), 0 < N →
    let m := frozenGrowthScale N N
    let T := a + 1 - m
    η / Real.sqrt m ≤ ξ →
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
      ∀ {E : Set Ω}, MeasurableSet[F.filtration a] E → P E ≠ 0 → ∀ center : ℝ,
      let Z (ω : Ω) (r x : ℝ) := U.field ω r x - V.field ω r x
      let j (ω : Ω) (r x : ℝ) := regularizedCoeff η (U.field ω r x) - regularizedCoeff η (V.field ω r x)
      let ρ₀ := normalizedGapMeasure (fun ω x => Z ω a x) E
      (∀ᵐ ω ∂P, ω ∈ E → (∫ x, Z ω a x) ∈ Icc (low*m) (high*m)) →
      (∀ᵐ ω ∂P, ω ∈ E → Integrable (fun x => (x-center)^4) (ρ₀ ω) ∧
        (∫ x, (x-center)^4 ∂ρ₀ ω) ≤ C*m^2) →
      (∀ n ≤ N+1, ∀ᵐ ω ∂P, ω ∈ E →
        (∑ i ∈ Finset.range n, (∫ x, heatFlow
          (fun y => Real.exp (-(3/16 : ℝ)*((y-center)/Real.sqrt (frozenGrowthScale N i))^2))
          (frozenGrowthTime a N i-a) x * V.field ω a x) / frozenGrowthScale N i) ≤ B*n) →
      ∃ S : FrozenSelectedGrowthStop W a T m κ c low high j Z,
        S.event ⊆ E ∧ S.event =ᵐ[P] E := by
  obtain ⟨c',ξ,hc',hξ,hGrowth⟩ := exists_regularizedFrozen_power_growth
    hκ (by norm_num : (0 : ℝ) < 1/10) hB hC hLow
  let c := min c' low / 2
  have hc : 0 < c := div_pos (lt_min hc' hLow) zero_lt_two
  have hcc' : c < c' := (half_lt_self (lt_min hc' hLow)).trans_le (min_le_left _ _)
  have hcl : c ≤ low := (half_lt_self (lt_min hc' hLow)).le.trans (min_le_right _ _)
  refine ⟨c,ξ,hc,hξ,?_⟩
  intro Ω mΩ P _ F W η a R hη ha N hN m T hηm f hf hfI Bf hBf U V hU₀ hV₀ hU hV hPU hPV hOrd E hE hEP center
    Z j ρ₀ hStart hQuartic hScreen
  have hm : 0 < m := frozenGrowthScale_pos N N
  have hm₁ : m ≤ 1 := by
    simpa [m, frozenGrowthScale] using frozenGrowthScale_antitone N (Nat.zero_le N)
  have haT : a ≤ T := by dsimp only [T]; linarith
  obtain ⟨E₀,M,A,d,hSub,hEae,hEm,hMc,hMass,hA₀,hA,hAT,hAc,hAa,hAm,hd,hdB,hdpos,hAM,hdOutside,
    hMm,hMjoint,hdEq,hMA,hA₂,k,hk,hAN⟩ := U.exists_frozen_replay_density hη hf hfI hBf V ha haT
    hU hV hPU hPV hOrd hE (mul_pos hLow hm) hStart
  let Q := likelihoodMeasure P (A T)
  have hE₀P : P E₀ ≠ 0 := fun he => hEP ((measure_congr hEae).symm.trans he)
  have hQeq : Q E₀ = P E₀ := by
    have hOne : (1 : Ω → ℝ) =ᵐ[P] P[A T | F.filtration a] := by
      filter_upwards [hA.condExp_ae_eq haT] with ω hω
      exact (hω.trans (hAa ω)).symm
    have hTrim := likelihoodMeasure_trim_eq_of_condExp_one F.filtration a
      ((hA.adapted T).mono (F.filtration.le T)).measurable (hA.integrable T) (hA₀ T) hAT
      hOne
    have hCon := congrArg (fun ν : @Measure Ω (F.filtration a) => ν E₀) hTrim
    simpa only [trim_measurableSet_eq (F.filtration.le a) hEm] using hCon
  have hE₀Q : Q E₀ ≠ 0 := hQeq.symm ▸ hE₀P
  let Q₀ := Q[|E₀]
  have hQ₀P : Q₀ ≪ P := cond_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E₀ :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hEm))
  have hd₀ (ω : Ω) : 0 ≤ d ω := by
    rcases hdOutside ω with h | h
    · exact h.symm.le
    · exact (hdpos ω h).le
  have hDgap (r : ℝ) (hr : r ∈ Icc a T) : ∀ᵐ ω ∂P,
      (d ω ≠ 0 ∨ ω ∈ E₀) → A r ω = d ω * ∫ x, Z ω r x := by
    filter_upwards [hMass r hr] with ω hω h
    have he : ω ∈ E₀ := h.elim
      (fun hw => (hdOutside ω).resolve_left hw) id
    rw [hAM r hr ω he, hω]
  have hQInit : ∀ᵐ ω ∂Q₀, low*m ≤ ∫ x, Z ω a x := by
    filter_upwards [hQ₀P.ae_le hStart,hE₀] with ω hω he
    exact (hω (hSub he)).1
  have hQQuartic : ∀ᵐ ω ∂Q₀,
      Integrable (fun x => (x-center)^4) (normalizedGapMeasure (fun ω x => Z ω a x) E₀ ω) ∧
        (∫ x, (x-center)^4 ∂normalizedGapMeasure (fun ω x => Z ω a x) E₀ ω) ≤ C*m^2 := by
    filter_upwards [hQ₀P.ae_le hQuartic,hE₀] with ω hω he
    have hEq : normalizedGapMeasure (fun ω x => Z ω a x) E₀ ω = ρ₀ ω := by
      simp [normalizedGapMeasure, ρ₀, he, hSub he]
    exact hEq ▸ hω (hSub he)
  have hMrel : ∀ᵐ ω ∂Q₀, ∀ r ∈ Icc a T, M r ω = A r ω / d ω := by
    filter_upwards [hE₀] with ω hω r hr
    rw [hAM r hr ω hω, mul_div_cancel_left₀ _ (hdpos ω hω).ne']
  have hGrow := hGrowth hη ha N hN hηm hf hfI hBf U V hU₀ hV₀ hU hV hPU hPV
    (fun r hr => ae_of_all _ fun ω => hOrd r hr ω)
    k hk hA hA₀ hAT hA₂ hAa hAc hAm hEm hE₀P hE₀Q hd (inv_nonneg.mpr (mul_pos hLow hm).le)
    hdB hd₀ hdpos hAN hDgap M center hQInit hQQuartic
    (fun n hn => by
      filter_upwards [hQ₀P.ae_le (hScreen n hn),hE₀] with ω hω he
      exact hω (hSub he)) hMrel
  have hStartFloor (ω : Ω) (hω : ω ∈ E₀) : c*m^(1+κ) ≤ M a ω := by
    have hp : m^(1+κ) ≤ m := Real.rpow_le_self_of_le_one hm.le hm₁ (by linarith)
    exact ((mul_le_mul_of_nonneg_left hp hc.le).trans (mul_le_mul_of_nonneg_right hcl hm.le)).trans
      (hMA ω hω).1
  have hdLower (ω : Ω) (hω : d ω ≠ 0) : ω ∈ E₀ ∧ (high*m)⁻¹ ≤ d ω := by
    have he := (hdOutside ω).resolve_left hω
    refine ⟨he,?_⟩
    rw [hdEq,indicator_of_mem he]
    exact inv_anti₀ ((mul_pos hLow hm).trans_le (hMA ω he).1) (hMA ω he).2
  obtain ⟨τ,hτ,hτI,hFloor,hCap,hStop,hSurv⟩ := exists_selected_growth_response_stop (Q := Q₀)
    F.filtration haT hm hc hcc' (by linarith : 0 ≤ 1+κ) M A d hEm hMm (fun ω => (hMc ω).continuousOn)
    hStartFloor (inv_pos.mpr (mul_pos hHigh hm)) hdLower (fun ω he r hr => hAM r hr ω he)
  let S : FrozenSelectedGrowthStop W a T m κ c low high j Z :=
    ⟨E₀,hEm,hE₀P,M,A,d,k,τ,hMc,hMm,hMjoint,hMass,hMA,hA,hA₀,hAT,hAa,hAm,hQeq,
      hdEq,hd,hdB,hAM,hk,hAN,hτ,hτI,hFloor,hCap,hSurv,hStop.trans hGrow⟩
  exact ⟨S,hSub,hEae⟩

end SBM
