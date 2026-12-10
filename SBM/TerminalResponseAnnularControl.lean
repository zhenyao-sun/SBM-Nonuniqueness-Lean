import SBM.TerminalFourFieldResponse
import SBM.RegularizedLaterResponseMassBound
import SBM.RegularizedAnnularResponse
import SBM.CriticalTiltedLogTail

open Filter MeasureTheory ProbabilityTheory Set

namespace SBM.TerminalFourFieldResponse

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η a T : ℝ} {f : ℝ → ℝ} {d : BoundedPredictableField F}
variable {VPlus VMinus : RegularizedReplayState W η d}

set_option maxHeartbeats 3600000 in
/-- The actual response has a uniform stopped mass bound and annular
estimate under the selected frozen-gap tilt. -/
theorem stopped_mass_and_annulus
    (R : TerminalFourFieldResponse W η a T f VPlus VMinus)
    (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T) (hf : Measurable f) (hfI : Integrable f)
    {H B : ℝ}
    (hP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → R.plus.control z r x = 0)
    (hM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → R.minus.control z r x = 0)
    (hFP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → VPlus.control z r x = 0)
    (hFM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → VMinus.control z r x = 0)
    (hPosP : ∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ R.plus.field z r x)
    (hPosM : ∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ R.minus.field z r x)
    (hPosF : ∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ VMinus.field z r x)
    (k : PredictableL2 F) (j : Field Ω)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun z => j z.1 z.2.1 z.2.2)))
    {d₀ : Ω → ℝ} (hd₀ : StronglyMeasurable[F.filtration a] d₀) {L : ℝ} (hdL : ∀ ω, ‖d₀ ω‖ ≤ L)
    {A : ℝ → Ω → ℝ} (hA : Martingale A F.filtration P)
    (hA₀ : ∀ r ω, 0 ≤ A r ω) (hAT : (∫ ω, A T ω ∂P) = 1)
    (hAm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then A z.2 z.1 else 0))
    (hAN : ∀ t ∈ Icc a T, A t =ᵐ[P] fun ω => 1 + d₀ ω * W.walshProcess k t ω)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτI : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ)
    (hCap : ∀ ω r, d₀ ω ≠ 0 → r ∈ Icc a (τ ω) → δ ≤ A r ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEQ : likelihoodMeasure P (A T) E ≠ 0)
    (M : ℝ → Ω → ℝ)
    (hMass : ∀ ω ∈ E, 0 < d₀ ω ∧ ∀ r ∈ Icc a T, A r ω = d₀ ω * M r ω)
    {m θ β κ c₀ α B₀ Ls center : ℝ} (hm : 0 < m) (hh : m + (T-a) ≤ 1)
    (hκ : κ < 1) (hc₀ : 0 < c₀) (hα : 0 < α) (hB₀ : 0 ≤ B₀) (hLs : 0 ≤ Ls)
    (hFloor : ∀ ω ∈ E, ∀ r ∈ Icc a (τ ω), c₀ * (m + (r-a)) ^ (1+κ) ≤ M r ω)
    (Z : Field Ω)
    (hZ : ∀ r ∈ Ioc a T, ∀ᵐ ω ∂P, ω ∈ E →
      Integrable (Z ω r) ∧ (∫ x, Z ω r x) = M r ω ∧
        ∀ᵐ x ∂volume, 0 ≤ Z ω r x ∧ j ω r x ^ 2 ≤ Z ω r x)
    (hZmeas : ∀ r ∈ Ioc a T, Measurable (fun z : Ω × ℝ => Z z.1 r z.2) ∧ Measurable (M r))
    (n : ℕ) (hn : θ*β ≤ (1-2*θ)*n) :
    let Q₀ := (likelihoodMeasure P (A T))[|E]
    let L₀ := 2*Ls + (2*Real.sqrt (2/c₀)/(1-κ))^2
    let C₁ := (1 + Real.sqrt 2) * Ls
    let C₂ := Real.sqrt (2/c₀) * (Real.sqrt L₀ * (Real.sqrt B₀ + Real.sqrt 2))
    let Lann := C₁ + (C₁ + C₂ / ((1-κ)/2)) * ((n.factorial : ℝ) / (min (α/2) (1/64))^n)
    (∀ᵐ ω ∂Q₀, (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |R.source ω p.1 p.2| ∂intensity) ≤ Ls) →
    (∀ r ∈ Ioc a T, ∀ᵐ ω ∂Q₀,
      (∫ p in Ioc a r ×ˢ {x : ℝ | |x-center| ≤ 4*(m+(r-a))^θ}, |R.source ω p.1 p.2| ∂intensity) ≤
        Ls*(m+(r-a))^(θ*β)) →
    (∀ r ∈ Ioc a T, ∀ v ∈ Ioc a r,
      (∫ ω, ∫ x in {x | (m+(r-a))^θ/2 < |x-center|}, Z ω v x / M v ω ∂volume ∂Q₀) ≤
        B₀ * Real.exp (-α * ((m+(r-a))^θ)^2 / (m+(r-a)))) →
    ∃ Vstop : ℝ → Ω → ℝ,
      (∀ r ∈ Icc a T, ∀ᵐ ω ∂Q₀, Integrable (R.gap ω r)) ∧
      (∀ r ∈ Ioc a T, Integrable (Vstop r) Q₀ ∧ 0 ≤ᵐ[Q₀] Vstop r ∧
        (∫ ω, Vstop r ω ∂Q₀) ≤ L₀) ∧
      (∀ r ∈ Ioc a T, ∀ᵐ ω ∂Q₀, r ≤ τ ω → (∫ x, R.gap ω r x) = Vstop r ω) ∧
      ∀ r ∈ Ioc a T, let rad := (m+(r-a))^θ
        (∫ ω in {ω | r < τ ω},
          (∫ x in {x | rad ≤ |x-center| ∧ |x-center| ≤ 2*rad}, R.gap ω r x) ∂Q₀) ≤
          Lann * (m+(r-a))^(θ*β) := by
  intro Q₀ L₀ C₁ C₂ Lann hBudget hLocal hTail
  let Q := likelihoodMeasure P (A T)
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability (hA.integrable T) (ae_of_all _ (hA₀ T)) hAT
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQ₀P : Q₀ ≪ P := hQ₀Q.trans (withDensity_absolutelyContinuous _ _)
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  have hU := R.upperPlus_mild
  have hV := R.plus_mild
  have hX := R.upperMinus_mild
  have hY := R.frozenMinus_mild
  have hb := R.plus.source_predictable.max VPlus.source_predictable
  have hc := R.plus.source_predictable
  have hd := R.minus.source_predictable.max VMinus.source_predictable
  have he := VMinus.source_predictable
  obtain ⟨hbi,hci,hdi,hei⟩ := R.source_integrability hη hP hM hFP hFM
  obtain ⟨hPosU,hPosV,hPosX,hPosY⟩ := R.fields_ae_nonnegative hPosP hPosM hPosF
  have hOrd (r : ℝ) (hr : r ∈ Icc a T) (x : ℝ) : ∀ᵐ ω ∂P,
      0 ≤ R.gap ω r x ∧ R.coefficient ω r x ^ 2 ≤ 2 * R.gap ω r x :=
    (R.gap_bounds hη r ⟨ha.le.trans hr.1,hr.2⟩ x).mono fun _ h => ⟨h.1,h.2.2.2⟩
  obtain ⟨V,hVc,hVe,hVmean⟩ := hU.exists_uniform_later_response_mass hη ha haT hf hfI
    hV hX hY hb hc hd he hbi hci hdi hei k j hk hd₀ hdL hA (hA₀ T) hAT hAm hAN hτ hτI
    hδ hCap hE hEQ M hMass hm hh hκ hc₀ hLs hFloor Z hZ hPosU hPosV hPosX hPosY
    hOrd (fun x => hQ₀P.ae_le (R.gap_zero x)) hBudget
  let Vstop (r : ℝ) (ω : Ω) := V (min r (τ ω)) ω
  have hStop (r : ℝ) (hr : r ∈ Ioc a T) : Integrable (Vstop r) Q₀ ∧ 0 ≤ᵐ[Q₀] Vstop r ∧
      (∫ ω, Vstop r ω ∂Q₀) ≤ L₀ := by
    have hr' := Ioc_subset_Icc_self hr
    exact ⟨(hVmean r hr').1, hVc.mono fun ω h => h.2 _ ⟨le_min hr'.1 (hτI ω).1,
      (min_le_left _ _).trans hr'.2⟩, (hVmean r hr').2⟩
  have hActive (r : ℝ) (hr : r ∈ Ioc a T) : ∀ᵐ ω ∂Q₀, r ≤ τ ω →
      (∫ x, R.gap ω r x) = Vstop r ω := by
    filter_upwards [hVe r (Ioc_subset_Icc_self hr)] with ω h hrτ
    simpa only [Vstop, min_eq_left hrτ] using h.symm
  have hSliceMap (r : ℝ) : Measurable (fun z : Ω × ℝ => R.gap z.1 r z.2) :=
    (((hU.predictable.sub hV.predictable).add (hX.predictable.sub hY.predictable)).mono
      F.predictable_le le_rfl).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hInt (r : ℝ) (hr : r ∈ Icc a T) : ∀ᵐ ω ∂Q₀, Integrable (R.gap ω r) := by
    have hr' : r ∈ Ioc 0 T := ⟨ha.trans_le hr.1, hr.2⟩
    have hiU := (hU.integrable_and_integral_spatial_field hr'.1 hr'.2 hf hfI hb hbi (hPosU r hr')).1.prod_right_ae
    have hiV := (hV.integrable_and_integral_spatial_field hr'.1 hr'.2 hf hfI hc hci (hPosV r hr')).1.prod_right_ae
    have hiX := (hX.integrable_and_integral_spatial_field hr'.1 hr'.2 hf hfI hd hdi (hPosX r hr')).1.prod_right_ae
    have hiY := (hY.integrable_and_integral_spatial_field hr'.1 hr'.2 hf hfI he hei (hPosY r hr')).1.prod_right_ae
    apply hQ₀P.ae_le
    filter_upwards [hiU,hiV,hiX,hiY] with ω hu hv hx hy
    exact (hu.sub hv).add (hx.sub hy)
  have hPosGap (r : ℝ) (hr : r ∈ Icc a T) : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 0 ≤ R.gap ω r x := by
    have hMeas : MeasurableSet {z : Ω × ℝ | 0 ≤ R.gap z.1 r z.2} :=
      measurableSet_le measurable_const (hSliceMap r)
    exact (Measure.ae_ae_comm (μ := P) (ν := volume) hMeas).2
      (ae_of_all _ fun x => (hOrd r hr x).mono fun _ h => h.1)
  have hZero : ∀ᵐ ω ∂Q₀, ∀ᵐ x ∂volume, R.gap ω a x = 0 := by
    apply hQ₀P.ae_le
    have hMeas : MeasurableSet {z : Ω × ℝ | R.gap z.1 a z.2 = 0} :=
      measurableSet_eq_fun (hSliceMap a) measurable_const
    exact (Measure.ae_ae_comm (μ := P) (ν := volume) hMeas).2 (ae_of_all _ R.gap_zero)
  have hZ₀ (r : ℝ) (hr : r ∈ Ioc a T) : ∀ᵐ ω ∂Q₀, Integrable (Z ω r) ∧
      (∫ x, Z ω r x) = M r ω ∧ 0 < M r ω ∧ ∀ᵐ x ∂volume, 0 ≤ Z ω r x := by
    filter_upwards [hQ₀P.ae_le (hZ r hr), hE₀,
      hQ₀Q.ae_le (likelihood_density_pos_ae F.filtration hA hr.2 hA₀ hAT)] with ω hz hw hp
    obtain ⟨hzI,hzM,hzP⟩ := hz hw
    have hd := hMass ω hw
    rw [hd.2 r (Ioc_subset_Icc_self hr)] at hp
    exact ⟨hzI,hzM,pos_of_mul_pos_right hp hd.1.le,hzP.mono fun _ h => h.1⟩
  have hPair (r : ℝ) (hr : r ∈ Ioc a T) : ∀ᵐ ω ∂Q₀, r ≤ τ ω →
      (∫ x, R.gap ω r x) = Vstop r ω ∧ c₀*(m+(r-a))^(1+κ) ≤ M r ω ∧
      ∀ᵐ x ∂volume, R.coefficient ω r x ^ 2 ≤ 2*R.gap ω r x ∧ j ω r x ^ 2 ≤ Z ω r x := by
    have hCoeff (x : ℝ) := (hOrd r (Ioc_subset_Icc_self hr) x).mono fun _ h => h.2
    have hσ : Measurable (fun z : Ω × ℝ => R.coefficient z.1 r z.2) := by
      have hc' : Continuous (regularizedCoeff η) := (Real.continuous_sqrt.comp
        ((continuous_id.max continuous_const).add continuous_const)).sub continuous_const
      have hTest {u : Field Ω}
          (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)) :
          Measurable (fun z : Ω × ℝ => regularizedCoeff η (u z.1 r z.2)) :=
        hc'.measurable.comp ((hu.mono F.predictable_le le_rfl).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      exact ((hTest hU.predictable).sub (hTest hV.predictable)).add
        ((hTest hX.predictable).sub (hTest hY.predictable))
    have hMeas : MeasurableSet {z : Ω × ℝ | R.coefficient z.1 r z.2 ^ 2 ≤ 2 * R.gap z.1 r z.2} :=
      measurableSet_le (hσ.pow_const 2) ((hSliceMap r).const_mul 2)
    have hCoeff' : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, R.coefficient ω r x ^ 2 ≤ 2*R.gap ω r x :=
      (Measure.ae_ae_comm (μ := P) (ν := volume) hMeas).2 (ae_of_all _ hCoeff)
    filter_upwards [hActive r hr, hQ₀P.ae_le hCoeff', hQ₀P.ae_le (hZ r hr), hE₀] with
      ω hx hc hz hw ht
    exact ⟨hx ht,hFloor ω hw r ⟨hr.1.le,ht⟩,hc.and ((hz hw).2.2.mono fun _ h => h.2)⟩
  refine ⟨Vstop,hInt,hStop,hActive,?_⟩
  intro r hr rad
  have hSub (v : ℝ) (hv : v ∈ Ioc a r) : v ∈ Ioc a T := ⟨hv.1,hv.2.trans hr.2⟩
  have hGlob : ∀ᵐ ω ∂Q₀, (∫ p in Ioc a r ×ˢ (univ : Set ℝ), |R.source ω p.1 p.2| ∂intensity) ≤ Ls := by
    have hSrc : Integrable (fun p : Ω × SpaceTime => R.source p.1 p.2.1 p.2.2) (P.prod intensity) :=
      (hbi.sub hci).add (hdi.sub hei)
    filter_upwards [hBudget,hQ₀P.ae_le hSrc.prod_right_ae] with ω hB hi
    exact (setIntegral_mono_set hi.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
      (Set.prod_mono (Ioc_subset_Ioc_right hr.2) le_rfl).eventuallyLE).trans hB
  have hAnn := hU.annular_response_of_selected_slices hη ha hr.1.le hr.2 hf hfI hV hX hY
    hb hc hd he hbi hci hdi hei k j hk hd₀ hdL hA (hA₀ T) hAT hAm hAN hτ hτI hδ hCap hE hEQ
    M hMass hm (hh.trans' (by linarith [hr.2])) hκ hc₀ hα (show 0 ≤ L₀ by dsimp [L₀]; positivity)
    hB₀ hLs Z V (fun v hv => hPosGap v ⟨hv.1,hv.2.trans hr.2⟩) hZero hGlob (hLocal r hr)
    (fun v hv => hInt v ⟨hv.1,hv.2.trans hr.2⟩)
    (fun v hv => ⟨(hStop v (hSub v hv)).1,(hStop v (hSub v hv)).2.1⟩)
    (fun v hv => (hStop v (hSub v hv)).2.2) (fun v hv => hPair v (hSub v hv))
    (fun v hv => hZ₀ v (hSub v hv)) (hTail r hr) (fun v hv => hZmeas v (hSub v hv)) n hn
  exact hAnn

end SBM.TerminalFourFieldResponse
