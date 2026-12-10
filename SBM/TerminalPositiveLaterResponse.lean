import SBM.TerminalResponseInteriorControl
import SBM.TerminalIntegratedResponseOrder
import SBM.FrozenSelectedStopEstimates
import SBM.RegularizedFrozenSelectedTail

open Filter MeasureTheory ProbabilityTheory Set
open SBM.SelectionInteriorCutoff

namespace SBM.TerminalFourFieldResponse

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 4500000 in
/-- The actual two forced terminal branches have positive response
against the surviving frozen-gap cutoff once the two quantitative
losses fit the observation window. -/
theorem selected_later_response
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf)}
    (R : TerminalFourFieldResponse W η a T f U V)
    {Hbox Bbox : ℝ} (hBox : a ≤ Hbox)
    (hPU : ∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-Bbox) Bbox → U.control ω r x = 0)
    (hPV : ∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-Bbox) Bbox → V.control ω r x = 0)
    (hTP : ∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Bbox) Bbox → R.plus.control ω r x = 0)
    (hTM : ∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Bbox) Bbox → R.minus.control ω r x = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x)
    (hPosP : ∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ R.plus.field ω r x)
    (hPosM : ∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ R.minus.field ω r x)
    (hOrd : ∀ r ∈ Icc a T, ∀ ω x, V.field ω r x ≤ U.field ω r x)
    {m θ β κ c low high : ℝ} (hm : 0 < m) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1)
    (hκ : κ < 1) (hq : 0 ≤ 1+κ) (hPow : 0 < θ*β-(1+κ))
    (hc : 0 < c) (hLow : 0 < low) (hHigh : 0 < high)
    (hh : m+(T-a) ≤ 1)
    (S : FrozenSelectedGrowthStop W a T m κ c low high
      (fun ω r x => regularizedCoeff η (U.field ω r x)-regularizedCoeff η (V.field ω r x))
      (fun ω r x => U.field ω r x - V.field ω r x))
    {b L Ls center Cgen : ℝ} (hb : 0 < b) (hL : 0 ≤ L) (hLs : 0 ≤ Ls)
    (hCgen : 0 ≤ Cgen) (hTest : CenteredMovingInteriorTestFamily Cgen)
    (n : ℕ) (hn : θ*β ≤ (1-2*θ)*n) :
    let Q₀ := S.tilted
    let Z (r : ℝ) (ω : Ω) (x : ℝ) := U.field ω r x - V.field ω r x
    let ρ₀ := normalizedGapMeasure (Z a) S.event
    let h (r : ℝ) := m+(r-a)
    let B := L+Real.sqrt 2
    let α := min (b/4) (1/16) / 4
    let Lmass := 2*Ls + (2*Real.sqrt (2/c)/(1-κ))^2
    let C₁ := (1+Real.sqrt 2)*Ls
    let C₂ := Real.sqrt (2/c)*(Real.sqrt Lmass*(Real.sqrt B+Real.sqrt 2))
    let Lann := C₁ + (C₁+C₂/((1-κ)/2))*((n.factorial : ℝ)/(min (α/2) (1/64))^n)
    let K := Ls*2^(1+κ)/(c*(1-(1/2 : ℝ)^(θ*β-(1+κ)))) +
      Cgen*Lann/(c*(θ*β-(1+κ)))
    (∀ᵐ ω ∂Q₀, Integrable (fun x => Real.exp (b*(x-center)^2/m)) (ρ₀ ω) ∧
      (∫ x, Real.exp (b*(x-center)^2/m) ∂ρ₀ ω) ≤ L) →
    (∀ᵐ ω ∂Q₀, (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |R.source ω p.1 p.2| ∂intensity) ≤ Ls) →
    (∀ᵐ ω ∂Q₀, ∀ r ∈ Icc a T, ∀ k ∈ ({2,4} : Set ℝ),
      (∫ p in Ioc a r ×ˢ {x : ℝ | |x-center| ≤ k*h r^θ}, |R.source ω p.1 p.2| ∂intensity) ≤
        Ls*h r^(θ*β)) →
    ∀ t ∈ Ioo a T,
      1/10 + B*Real.exp (-min (b/4) (1/16)*(h t^θ)^2/h t) +
        (high/low)*K*h t^(θ*β-(1+κ)) ≤ 1/2 →
      low*m/2 ≤ ∫ ω in {ω | t < S.τ ω},
        (∫ x, movingCutoff interiorCutoffProfile m θ (t-a) (x-center) *
          (R.plus.field ω t x - R.minus.field ω t x)) ∂P[|S.event] := by
  intro Q₀ Z ρ₀ h B α Lmass C₁ C₂ Lann K hInit hBudget hLocal t ht hLoss
  let j (ω : Ω) (r x : ℝ) :=
    regularizedCoeff η (U.field ω r x)-regularizedCoeff η (V.field ω r x)
  have hPF (r : ℝ) (hr : r ∈ Ioc 0 T) (x : ℝ) : ∀ᵐ ω ∂P, 0 ≤ V.field ω r x :=
    ae_of_all _ fun ω => hPosV ω r x hr
  have hFP (ω : Ω) (r x : ℝ) (hr : 0 < r)
      (hx : (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Bbox) Bbox) : U.control ω r x = 0 :=
    hPU ω r x hr (fun h => hx ⟨⟨h.1.1,h.1.2.trans hBox⟩,h.2⟩)
  have hFM (ω : Ω) (r x : ℝ) (hr : 0 < r)
      (hx : (r,x) ∉ Ioc 0 Hbox ×ˢ Icc (-Bbox) Bbox) : V.control ω r x = 0 :=
    hPV ω r x hr (fun h => hx ⟨⟨h.1.1,h.1.2.trans hBox⟩,h.2⟩)
  have hZ (r : ℝ) (hr : r ∈ Ioc a T) : ∀ᵐ ω ∂P, ω ∈ S.event →
      Integrable (Z r ω) ∧ (∫ x, Z r ω x) = S.M r ω ∧
        ∀ᵐ x ∂volume, 0 ≤ Z r ω x ∧ j ω r x ^ 2 ≤ Z r ω x := by
    have hr' : r ∈ Ioc 0 T := ⟨ha.trans hr.1,hr.2⟩
    have h1 := U.integrable_spatial_field hη hf hfI hBf hr'.1 hPU (fun ω x => hPosU ω r x hr')
    have h2 := V.integrable_spatial_field hη hf hfI hBf hr'.1 hPV (fun ω x => hPosV ω r x hr')
    filter_upwards [h1.prod_right_ae,h2.prod_right_ae,S.mass_version r (Ioc_subset_Icc_self hr)] with
      ω hu hv hvM _
    refine ⟨hu.sub hv,hvM.symm,ae_of_all _ fun x => ?_⟩
    have ho := hOrd r (Ioc_subset_Icc_self hr) ω x
    refine ⟨sub_nonneg.mpr ho, ?_⟩
    simpa only [j,Z,abs_of_nonneg (sub_nonneg.mpr ho)] using
      (regularizedCoeff_sq_sub_le hη (hPosU ω r x hr') (hPosV ω r x hr'))
  have hZmeas (r : ℝ) (hr : r ∈ Ioc a T) :
      Measurable (fun z : Ω × ℝ => Z r z.1 z.2) ∧ Measurable (S.M r) :=
    ⟨((U.field_predictable.sub V.field_predictable).mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)),
      (S.measurable_mass r (Ioc_subset_Icc_self hr)).mono (F.filtration.le r) le_rfl⟩
  have hDgap (v : ℝ) (hv : v ∈ Icc a T) : ∀ᵐ ω ∂P, ω ∈ S.event → S.A v ω =
      S.d ω * ∫ x, Z v ω x := by
    filter_upwards [S.mass_version v hv] with ω hω hs
    rw [S.density_eq v hv ω hs,hω]
  have hTail (r : ℝ) (hr : r ∈ Ioc a T) (v : ℝ) (hv : v ∈ Ioc a r) :
      (∫ ω, ∫ x in {x | h r^θ/2 < |x-center|}, Z v ω x / S.M v ω ∂volume ∂Q₀) ≤
        B*Real.exp (-α*(h r^θ)^2/h r) := by
    have hvT : v ≤ T := hv.2.trans hr.2
    have hhr : 0 < h r := add_pos hm (sub_pos.mpr hr.1)
    have ht := U.frozen_selected_normalized_tail_le hη hf hfI hBf V ha ha le_rfl hv.1 hvT hPU hPV
      (fun s hs ω x => hPosU ω s x ⟨ha.trans_le hs.1,hs.2.trans hvT⟩)
      (fun s hs ω x => hPosV ω s x ⟨ha.trans_le hs.1,hs.2.trans hvT⟩)
      (fun s hs => ae_of_all _ (hOrd s ⟨hs.1,hs.2.trans hvT⟩))
      S.martingale S.nonnegative S.mean_one S.event_measurable
      (inv_nonneg.mpr (mul_pos hLow hm).le) S.reciprocal_measurable S.reciprocal_bound
      (fun ω hw => S.inverse_pos hm hLow hw)
      (fun s hs => hDgap s ⟨hs.1,hs.2.trans hvT⟩) S.tilted_event_nonzero hb hm
      (h := h r) (by dsimp [h]; linarith [hr.1])
      (by dsimp [h]; linarith [hv.2]) (div_pos (Real.rpow_pos_of_pos hhr θ) zero_lt_two) hInit
    have he : (∫ ω, ∫ x in {x | h r^θ/2 < |x-center|}, Z v ω x / S.M v ω ∂volume ∂Q₀) =
        ∫ ω, ∫ x in {x | h r^θ/2 < |x-center|}, Z v ω x / (∫ y, Z v ω y) ∂volume ∂Q₀ := by
      apply integral_congr_ae
      filter_upwards [S.tilted_absolutelyContinuous.ae_le (S.mass_version v ⟨hv.1.le,hvT⟩)] with ω hw
      rw [hw]
    rw [he]
    convert ht using 2
    dsimp only [α]
    ring
  have hα : 0 < α := div_pos (lt_min (by positivity) (by norm_num)) (by norm_num)
  have hδ : 0 < (high*m)⁻¹*(c*m^(1+κ)) :=
    mul_pos (inv_pos.mpr (mul_pos hHigh hm)) (mul_pos hc (Real.rpow_pos_of_pos hm _))
  obtain ⟨Vstop,hInt,hStop,hActive,hAnn⟩ := R.stopped_mass_and_annulus hη ha haT hf hfI
    hTP hTM hFP hFM hPosP hPosM hPF S.k j S.integrand_eq S.reciprocal_measurable S.reciprocal_bound
    S.martingale S.nonnegative S.mean_one S.stopped_history S.walsh_eq S.stopping S.stopping_range
    hδ S.cap S.event_measurable S.tilted_event_nonzero S.M
    (fun ω hw => ⟨S.inverse_pos hm hLow hw,fun s hs => S.density_eq s hs ω hw⟩)
    hm hh hκ hc hα (show 0 ≤ B by dsimp [B]; positivity) hLs S.floor (fun ω r x => Z r ω x)
    hZ hZmeas n hn hBudget
    (fun r hr => hLocal.mono fun _ ho => ho r (Ioc_subset_Icc_self hr) 4 (by simp)) hTail
  have hLann : 0 ≤ Lann := by
    have hκ' : 0 < 1-κ := sub_pos.mpr hκ
    dsimp only [Lann,C₁,C₂,Lmass,B]
    positivity
  have hErr := R.moving_cutoff_error hη ha haT hf hfI hTP hTM hFP hFM
    S.stopping (fun ω => (S.stopping_range ω).1) S.event_measurable S.event_nonzero
    S.martingale S.nonnegative S.mean_one (ae_of_all _ S.initial_density) S.tilted_event_nonzero
    (fun r hr => S.measurable_mass r (Ioc_subset_Icc_self hr)) S.joint_mass
    (S.reciprocal_measurable.measurable.mono (F.filtration.le a) le_rfl) S.reciprocal_bound
    (fun ω hw r hr => S.density_eq r (Ioc_subset_Icc_self hr) ω hw) hm hθ hθ' hh hc hq hLs hLann
    (show 0 ≤ Lmass by dsimp [Lmass]; positivity) hPow (mul_nonneg hHigh.le hm.le)
    (fun ω hw => S.inverse_ge hm hLow hw) Vstop
    (fun ω hw r hr htau => S.floor ω hw r ⟨hr.1.le,htau⟩)
    (hLocal.mono fun _ hw r hr => hw r hr 2 (by simp)) hBudget hInt hStop hActive hAnn
    Cgen hCgen hTest t (Ioo_subset_Icc_self ht)
  have hFixed := S.frozen_cutoff_lower (θ := θ) hη ha ht.1 ht.2 hm hLow hb hf hfI hBf U V
    hPU hPV hPosU hPosV hOrd hInit
  let φ (x : ℝ) := movingCutoff interiorCutoffProfile m θ (t-a) (x-center)
  have hφ : Measurable φ := by
    let test : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    exact test.continuous.measurable.comp ((measurable_id.sub_const center).div_const (h t^θ))
  have hOrd' := R.integrated_response_order hη hf hfI
    (show t ∈ Ioc 0 T from ⟨ha.trans ht.1,ht.2.le⟩) hTP hTM hFP hFM
    (hPosP t ⟨ha.trans ht.1,ht.2.le⟩) (hPosM t ⟨ha.trans ht.1,ht.2.le⟩)
    (hPF t ⟨ha.trans ht.1,ht.2.le⟩) (fun x => ae_of_all _ fun ω => hPosU ω t x ⟨ha.trans ht.1,ht.2.le⟩)
    S.event_nonzero (G := {ω | t < S.τ ω}) hφ (fun x => moving_interior_cutoff_bounds _ _ _ _)
  have hK : 0 ≤ K := by
    have hDen : 0 < 1-(1/2 : ℝ)^(θ*β-(1+κ)) :=
      sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hPow)
    dsimp only [K]
    positivity
  have hLoss' : 1/10 + B*Real.exp (-min (b/4) (1/16)*(h t^θ)^2/h t) +
      (high/low)*(K*h t^(θ*β-(1+κ))) ≤ 1/2 := by simpa only [mul_assoc] using hLoss
  have hFixed' : low*m*(1-1/10-B*Real.exp (-min (b/4) (1/16)*(h t^θ)^2/h t)) ≤
      ∫ ω in {ω | t < S.τ ω}, (∫ x, φ x * Z t ω x) ∂P[|S.event] := by
    simpa only [mul_comm (min (b/4) (1/16)), neg_mul, B] using hFixed
  have hComp : low*m*(1-1/10-B*Real.exp (-min (b/4) (1/16)*(h t^θ)^2/h t)) -
      high*m*(K*h t^(θ*β-(1+κ))) ≤ _ :=
    (sub_le_sub hFixed' (by simpa only [mul_assoc] using hErr)).trans hOrd'
  let loss := 1/10 + B*Real.exp (-min (b/4) (1/16)*(h t^θ)^2/h t)
  let error := K*h t^(θ*β-(1+κ))
  have hLossBudget : loss + (high/low)*error ≤ 1/2 := hLoss'
  have hErr₀ : 0 ≤ error := by
    have hht : 0 < h t := add_pos hm (sub_pos.mpr ht.1)
    dsimp only [error]
    positivity
  have hComp' : low*m*(1-loss) - high*m*error ≤
      ∫ ω in {ω | t < S.τ ω}, (∫ x, φ x * (R.plus.field ω t x - R.minus.field ω t x))
        ∂P[|S.event] := by
    have he : 1-loss = 1-1/10-B*Real.exp (-min (b/4) (1/16)*(h t^θ)^2/h t) := by
      dsimp only [loss]
      ring
    rw [he]
    exact hComp
  rw [show low*m/2 = low/2*m by ring]
  exact selected_response_positive_of_two_mass_bounds hm hLow hHigh.le hErr₀ hLossBudget le_rfl hComp'

end SBM.TerminalFourFieldResponse
