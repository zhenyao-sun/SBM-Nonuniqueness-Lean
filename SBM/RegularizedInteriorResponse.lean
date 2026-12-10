import SBM.RegularizedStoppedInteriorTest
import SBM.StoppedSpatialDensityBudget
import SBM.NormalizedInteriorSource
import SBM.NormalizedInteriorGenerator

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 4300000 in
/-- The actual stopped four-field interior response from its selected
mass floor, source budget and annular bound. The initial gap mass may
be random and enters only through its common upper bound. -/
theorem PrescribedRegularizedMildOn.interior_response_of_selected_slices
    {η a t T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t) (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c d e u v w y : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (X : PrescribedRegularizedMildOn W η T f d w) (Y : PrescribedRegularizedMildOn W η T f e y)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2))
    (he : Measurable[F.predictable] (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hdi : Integrable (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2) (P.prod intensity))
    (hei : Integrable (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2) (P.prod intensity))
    {ψ ψt : ℝ → ℝ → ℝ}
    (hψ : Continuous (fun p : SpaceTime => ψ p.1 p.2))
    (hψt : Continuous (fun p : SpaceTime => ψt p.1 p.2))
    (hLap : Continuous (fun p : SpaceTime => deriv (deriv (ψ p.1)) p.2))
    (hDiff : ∀ r, ContDiff ℝ 2 (ψ r))
    (hTime : ∀ r x, HasDerivAt (fun s => ψ s x) (ψt r x) r)
    {B BD L K R : ℝ} (hB : ∀ r x, |ψ r x| ≤ B) (hD : ∀ r x, |ψt r x| ≤ BD)
    (hL : ∀ r x, |deriv (ψ r) x| ≤ L) (hK : ∀ r x, |deriv (deriv (ψ r)) x| ≤ K)
    (hSupport : ∀ r x, R < |x| → ψ r x = 0 ∧ ψt r x = 0 ∧ deriv (deriv (ψ r)) x = 0)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτa : ∀ ω, a ≤ τ ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {A M : ℝ → Ω → ℝ} {d₀ : Ω → ℝ}
    (hA : Martingale A F.filtration P) (hA₀ : ∀ r ω, 0 ≤ A r ω)
    (hAT : (∫ ω, A T ω ∂P) = 1) (hAa : A a =ᵐ[P] 1)
    (hEQ : likelihoodMeasure P (A T) E ≠ 0)
    (hM : ∀ r ∈ Ioc a t, Measurable[F.filtration r] (M r))
    (hMm : Measurable (fun z : Ω × ℝ => M z.2 z.1))
    (hd₀ : Measurable d₀) {B₀ : ℝ} (hdB : ∀ ω, ‖d₀ ω‖ ≤ B₀)
    (hAM : ∀ ω ∈ E, ∀ r ∈ Ioc a t, A r ω = d₀ ω * M r ω)
    {m θ bPow q c₀ Bsrc Cgen Lann Ltot Lmass M₀ center : ℝ}
    (hm : 0 < m) (hθ : 0 ≤ θ) (hc₀ : 0 < c₀) (hq : 0 ≤ q)
    (hBsrc : 0 ≤ Bsrc) (hCgen : 0 ≤ Cgen) (hLann : 0 ≤ Lann) (hLmass : 0 ≤ Lmass)
    (hbq : 0 < bPow - q) (hM₀ : 0 ≤ M₀)
    (hStart : ∀ ω ∈ E, 1 ≤ M₀ * d₀ ω)
    (Vstop : ℝ → Ω → ℝ) :
    let P₀ := P[|E]
    let Q₀ := (likelihoodMeasure P (A T))[|E]
    let D (ω : Ω) (r x : ℝ) := (u ω r x - v ω r x) + (w ω r x - y ω r x)
    let S (ω : Ω) (r x : ℝ) := (b ω r x - c ω r x) + (d ω r x - e ω r x)
    let G (r x : ℝ) := ψt r x + deriv (deriv (ψ r)) x / 2
    let h (r : ℝ) := m + (r - a)
    let J (r : ℝ) := {x : ℝ | h r ^ θ ≤ |x - center| ∧ |x - center| ≤ 2 * h r ^ θ}
    (∀ r x, 0 ≤ ψ r x ∧ ψ r x ≤ 1) →
    (∀ r ∈ Icc a t, ∀ x, ψ r x ≠ 0 → |x - center| ≤ 2 * h r ^ θ) →
    (∀ r ∈ Ioc a t, ∀ x, |G r x| ≤ (J r).indicator (fun _ => Cgen / h r) x) →
    (∀ r ∈ Icc a t, ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 0 ≤ D ω r x) →
    (∀ᵐ ω ∂P₀, ∀ᵐ x ∂volume, D ω a x = 0) →
    (∀ ω ∈ E, ∀ r ∈ Ioc a t, r ≤ τ ω → c₀ * h r ^ q ≤ M r ω) →
    (∀ᵐ ω ∂Q₀, ∀ r ∈ Icc a t,
      (∫ p in Ioc a r ×ˢ {x : ℝ | |x - center| ≤ 2 * h r ^ θ}, |S ω p.1 p.2| ∂intensity) ≤
        Bsrc * h r ^ bPow) →
    (∀ᵐ ω ∂Q₀, (∫ p in Ioc a t ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ Ltot) →
    (∀ r ∈ Ioc a t, ∀ᵐ ω ∂Q₀, Integrable (D ω r)) →
    (∀ r ∈ Ioc a t, Integrable (Vstop r) Q₀ ∧ 0 ≤ᵐ[Q₀] Vstop r) →
    (∀ r ∈ Ioc a t, (∫ ω, Vstop r ω ∂Q₀) ≤ Lmass) →
    (∀ r ∈ Ioc a t, ∀ᵐ ω ∂Q₀, r ≤ τ ω → (∫ x, D ω r x) = Vstop r ω) →
    (∀ r ∈ Ioc a t, (∫ ω in {ω | r < τ ω}, (∫ x in J r, D ω r x) ∂Q₀) ≤ Lann * h r ^ bPow) →
    (∫ ω in {ω | t < τ ω}, (∫ x, ψ t x * D ω t x) ∂P₀) ≤
      M₀ * (Bsrc * 2 ^ q / (c₀ * (1 - (1 / 2 : ℝ) ^ (bPow - q))) +
        Cgen * Lann / (c₀ * (bPow - q))) * h t ^ (bPow - q) := by
  intro P₀ Q₀ D S G h J hψB hψSupp hGen hPos hZero hFloor hBudget hTotal
    hSpatial hV hVmean hVactive hAnn
  let ν := volume.restrict (Ioc a t)
  let Q := likelihoodMeasure P (A T)
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability (hA.integrable T)
    (ae_of_all _ (hA₀ T)) hAT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQ₀P : Q₀ ≪ P := cond_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hEm : MeasurableSet E := F.filtration.le a _ hE
  have hEQ₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hEm)
  have hEP₀ : ∀ᵐ ω ∂P₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hEm)
  have hτm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  obtain ⟨hSi, hGi, _, hWeak⟩ := U.stopped_moving_response_le hη ha hat htT hf hfI
    V X Y hb hc hd he hbi hci hdi hei hψ hψt hLap hDiff hTime hB hD hL hK hSupport
    hτ hτa hE hEP (fun r x => (hψB r x).1) hPos hZero
  let s (z : Ω × SpaceTime) := ψ z.2.1 z.2.2 * S z.1 z.2.1 z.2.2
  let g (z : Ω × SpaceTime) := G z.2.1 z.2.2 * D z.1 z.2.1 z.2.2
  have hSmPred : Measurable[F.predictable] (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) :=
    (hb.sub hc).add (hd.sub he)
  have hDmPred : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2) :=
    (U.predictable.sub V.predictable).add (X.predictable.sub Y.predictable)
  have hSm := hSmPred.mono F.predictable_le le_rfl
  have hDm := hDmPred.mono F.predictable_le le_rfl
  have hGm : Measurable (fun p : SpaceTime => G p.1 p.2) := (hψt.add (hLap.div_const _)).measurable
  have hsm : Measurable s := (hψ.measurable.comp measurable_snd).mul hSm
  have hgm : Measurable g := (hGm.comp measurable_snd).mul hDm
  have hSlice {U' : Field Ω} {k : ℝ → ℝ → ℝ}
      (hP : Measurable[F.predictable] (fun z : Ω × SpaceTime => U' z.1 z.2.1 z.2.2))
      (hk : Measurable (fun p : SpaceTime => k p.1 p.2)) (r : ℝ) :
      Measurable[(F.filtration r).prod (borel ℝ)]
        (fun p : Ω × ℝ => k r p.2 * U' p.1 r p.2) := by
    have hField := F.measurable_predictable_section hP r
    letI : MeasurableSpace Ω := F.filtration r
    exact ((hk.comp (measurable_const.prodMk measurable_id)).comp measurable_snd).mul hField
  have hAmeas (r : ℝ) : Measurable (A r) := (hA.1 r).measurable.mono (F.filtration.le r) le_rfl
  have hTrim (r : ℝ) (hr : r ∈ Ioc a t) :
      Q₀.trim (F.filtration.le r) = (likelihoodMeasure P₀ (A r)).trim (F.filtration.le r) :=
    selected_likelihood_trim_agrees_current F.filtration hA hr.1.le (hr.2.trans htT) hA₀ hAT hAa hE
  have hId (r : ℝ) (hr : r ∈ Ioc a t) : ∀ᵐ ω ∂P₀,
      A r ω = d₀ ω * M r ω ∧ (r ≤ τ ω → 0 < M r ω ∧ 1 ≤ M₀ * d₀ ω) :=
    hEP₀.mono fun ω hw => ⟨hAM ω hw r hr, fun hτr =>
      ⟨(mul_pos hc₀ (Real.rpow_pos_of_pos (add_pos hm (sub_pos.mpr hr.1)) _)).trans_le
        (hFloor ω hw r hr hτr), hStart ω hw⟩⟩
  let SR (p : Ω × ℝ) := if p.2 ≤ τ p.1 then (∫ x, ψ p.2 x * |S p.1 p.2 x|) / M p.2 p.1 else 0
  let GR (p : Ω × ℝ) := if p.2 ≤ τ p.1 then (∫ x, |G p.2 x| * D p.1 p.2 x) / M p.2 p.1 else 0
  let absS (p : Ω × ℝ) := if p.2 ≤ τ p.1 then (∫ x, |s (p.1,p.2,x)|) / M p.2 p.1 else 0
  let absG (p : Ω × ℝ) := if p.2 ≤ τ p.1 then (∫ x, |g (p.1,p.2,x)|) / M p.2 p.1 else 0
  obtain ⟨hSR, hSRle⟩ := normalized_stopped_interior_source_le hQ₀P hm ha.le hat hθ hc₀ hq
    hBsrc hbq hSm ((hbi.sub hci).add (hdi.sub hei)) hψ.measurable hψB hψSupp hBudget hTotal
    hτm hMm (hEQ₀.mono fun ω hw r hr => hFloor ω hw r hr)
  have hSpace (r : ℝ) (hr : r ∈ Ioc a t) :
      ∀ᵐ ω ∂Q₀, Integrable (D ω r) ∧ ∀ᵐ x ∂volume, 0 ≤ D ω r x :=
    (hSpatial r hr).and (hQ₀P.ae_le (hPos r ⟨hr.1.le, hr.2⟩))
  obtain ⟨hGR, hGRle⟩ := normalized_stopped_interior_generator_le hm hat hc₀ hq hCgen hLann
    hLmass hbq hτm hDm hGm hMm hV hVmean hSpace
    (fun r hr => ((hVactive r hr).and hEQ₀).mono fun ω hw hτr =>
      ⟨hw.1 hτr, hFloor ω hw.2 r hr hτr⟩) hGen hAnn
  have hSR' : SR = absS := by
    funext p
    by_cases hτr : p.2 ≤ τ p.1
    · rw [show SR p = _ from if_pos hτr, show absS p = _ from if_pos hτr]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [s, abs_mul, abs_of_nonneg (hψB p.2 x).1]
    · rw [show SR p = 0 from if_neg hτr, show absS p = 0 from if_neg hτr]
  have hRMeas {f' : Ω × SpaceTime → ℝ} (hf' : Measurable f') :
      Measurable (fun p : Ω × ℝ => if p.2 ≤ τ p.1 then (∫ x, f' (p.1,p.2,x)) / M p.2 p.1 else 0) := by
    have hF' : Measurable (fun p : (Ω × ℝ) × ℝ => f' (p.1.1,p.1.2,p.2)) :=
      hf'.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact Measurable.ite (measurableSet_le measurable_snd (hτm.comp measurable_fst))
      (hF'.stronglyMeasurable.integral_prod_right'.measurable.div hMm) measurable_const
  have hGR' : GR =ᵐ[Q₀.prod ν] absG := by
    have hGRm : Measurable GR := hRMeas ((hGm.comp measurable_snd).abs.mul hDm)
    have habsGm : Measurable absG := hRMeas hgm.abs
    have hEqM : MeasurableSet {p : Ω × ℝ | GR p = absG p} :=
      measurableSet_eq_fun hGRm habsGm
    apply (Measure.ae_prod_iff_ae_ae hEqM).2
    apply (Measure.ae_ae_comm (p := fun ω r => GR (ω,r) = absG (ω,r)) hEqM).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    filter_upwards [hSpace r hr] with ω hw
    by_cases hτr : r ≤ τ ω
    · rw [show GR (ω,r) = _ from if_pos hτr, show absG (ω,r) = _ from if_pos hτr]
      congr 1
      apply integral_congr_ae
      filter_upwards [hw.2] with x hx
      simp only [g, abs_mul, abs_of_nonneg hx]
    · rw [show GR (ω,r) = 0 from if_neg hτr, show absG (ω,r) = 0 from if_neg hτr]
  have hSAbs : Integrable absS (Q₀.prod ν) := by rw [← hSR']; exact hSR
  have hSle := stopped_spatial_expectation_le_of_normalized F.filtration hat hτ hEP
    hsm (fun r _ => hSlice hSmPred hψ.measurable r) hSi hd₀ hdB hM₀
    (fun r _ => hAmeas r) hM (fun r _ => ae_of_all _ (hA₀ r)) hTrim hId hSAbs
  have hGle := stopped_spatial_expectation_le_of_normalized F.filtration hat hτ hEP
    hgm (fun r _ => hSlice hDmPred hGm r) hGi hd₀ hdB hM₀
    (fun r _ => hAmeas r) hM (fun r _ => ae_of_all _ (hA₀ r)) hTrim hId (hGR.congr hGR')
  change _ ≤ M₀ * ∫ p, absS p ∂Q₀.prod ν at hSle
  change _ ≤ M₀ * ∫ p, absG p ∂Q₀.prod ν at hGle
  rw [← hSR'] at hSle
  rw [← integral_congr_ae hGR'] at hGle
  exact (hWeak.trans (add_le_add
    (hSle.trans (mul_le_mul_of_nonneg_left hSRle hM₀))
    (hGle.trans (mul_le_mul_of_nonneg_left hGRle hM₀)))).trans_eq (by ring)

end SBM
