import SBM.RegularizedResponseBackwardHeat
import SBM.FrozenSharedStoppedIntervalTest
import SBM.FrozenStoppedExpectedTest
import SBM.FrozenReciprocalRateIntegrability
import SBM.StoppedTestSourceBudget

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 3400000 in
/-- Apply the actual backward heat test to the four-field error on
the common growth stop. Under the selected likelihood, the
expected surviving comparison error is bounded by the stopped
source and the common-noise drift divided by the gap mass. -/
theorem PrescribedRegularizedMildOn.response_stopped_backward_heat_le
    {η a H T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H) (hHT : H ≤ T)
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
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (k : PredictableL2 F) (j : Field Ω)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun z => j z.1 z.2.1 z.2.2)))
    {d₀ : Ω → ℝ} (hd₀ : StronglyMeasurable[F.filtration a] d₀) {L : ℝ} (hdL : ∀ ω, ‖d₀ ω‖ ≤ L)
    {A : ℝ → Ω → ℝ} (hA : Martingale A F.filtration P)
    (hA₀ : ∀ ω, 0 ≤ A T ω) (hAT : (∫ ω, A T ω ∂P) = 1)
    (hAm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then A z.2 z.1 else 0))
    (hAN : ∀ t ∈ Icc a T, A t =ᵐ[P] fun ω => 1 + d₀ ω * W.walshProcess k t ω)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτI : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ)
    (hCap : ∀ ω r, d₀ ω ≠ 0 → r ∈ Icc a (τ ω) → δ ≤ A r ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEQ : likelihoodMeasure P (A T) E ≠ 0)
    (M : ℝ → Ω → ℝ)
    (hMass : ∀ ω ∈ E, 0 < d₀ ω ∧ ∀ r ∈ Icc a T, A r ω = d₀ ω * M r ω)
    (hφ₀ : ∀ x, 0 ≤ φ x) :
    let ψ (r x : ℝ) := heatFlow φ (H - r) x
    let D (ω : Ω) (r x : ℝ) := (u ω r x - v ω r x) + (w ω r x - y ω r x)
    let S (ω : Ω) (r x : ℝ) := (b ω r x - c ω r x) + (d ω r x - e ω r x)
    let σ (ω : Ω) (r x : ℝ) :=
      (regularizedCoeff η (u ω r x) - regularizedCoeff η (v ω r x)) +
      (regularizedCoeff η (w ω r x) - regularizedCoeff η (y ω r x))
    let J (r : ℝ) (ω : Ω) := ∫ x, ψ r x * D ω r x
    let Q := likelihoodMeasure P (A T)
    let Q₀ := Q[|E]
    let Source (ω : Ω) := ∫ r in a..H, if r ≤ τ ω then ∫ x, ψ r x * S ω r x else 0
    let F (z : Ω × ℝ) := if z.2 ≤ τ z.1 then
      (∫ x, ψ z.2 x * σ z.1 z.2 x * j z.1 z.2 x) / M z.2 z.1 else 0
    let Cross (ω : Ω) := ∫ r in a..H, F (ω, r)
    (∀ r ∈ Icc a H, ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 0 ≤ D ω r x) →
    (∀ᵐ ω ∂Q₀, ∀ᵐ x ∂volume, D ω a x = 0) →
    ∀ {Lₛ : ℝ},
    (∀ᵐ ω ∂Q₀, (∫ p in Ioc a H ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ Lₛ) →
    Integrable F (Q₀.prod (volume.restrict (Ioc a H))) ∧ Integrable Cross Q₀ ∧
    Integrable ({ω | H < τ ω}.indicator (J H)) Q₀ ∧
    (∫ ω in {ω | H < τ ω}, J H ω ∂Q₀) ≤ (∫ ω, Source ω ∂Q₀) + ∫ ω, Cross ω ∂Q₀ := by
  intro ψ D S σ J Q Q₀ Source Rate Cross hPos hZero Lₛ hBudget
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hA.integrable T) (ae_of_all _ hA₀) hAT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQ₀P := hQ₀Q.trans hQP
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  have hSm : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) :=
    ((((hb.sub hc).add (hd.sub he)).mono F.predictable_le le_rfl))
  have hSInt : Integrable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) (P.prod intensity) :=
    (hbi.sub hci).add (hdi.sub hei)
  have hψM : Measurable (fun p : SpaceTime => ψ p.1 p.2) :=
    (measurable_heatFlow_pair hφ.measurable).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hSI : Integrable Source Q₀ :=
    (integrable_stopped_source_of_path_budget hQ₀P ha.le haH ((abs_nonneg _).trans (hB 0))
      (hτ.measurable.mono hτ.measurableSpace_le le_rfl) S hSm hSInt hBudget ψ hψM
      (fun r x => abs_heatFlow_le hφ.measurable hB _ _)).1
  let R (ω : Ω) (r : ℝ) := ∫ x, ψ r x * S ω r x
  obtain ⟨g, hg, hR, hJ⟩ := U.exists_response_backward_heat_process hη ha haH hHT hf hfI
    V X Y hb hc hd he hbi hci hdi hei hφ hφI hB
  have haT := haH.trans hHT
  have hk₀ (z : Ω × SpaceTime) (hz : z.2.1 ∈ Ioc 0 a) : k.val z = 0 := by
    rw [hk, indicator_of_notMem]
    exact fun h => h ⟨mem_univ _, hz, mem_univ _⟩
  obtain ⟨V', N, hVc, hVe, hN, hNa, hStop⟩ :=
    W.exists_interval_tested_version_on_frozen_stop ha.le haT g k hk₀ hd₀ hdL hA hA₀ hAT hAm hAN
      hτ hτI hδ hCap haH J (J a) R hR (fun t ht => hJ t ht)
  let gτ := g.restrict {p | p.2.1 ≤ τ p.1}
    (F.predictable_throughStoppingTime hτ (fun ω => ha.le.trans (hτI ω).1))
  have hgZero : (gτ.restrictTime a).val =ᵐ[noiseProductMeasure P] 0 := by
    have hne : ∀ᵐ p ∂noiseProductMeasure P, p.2.1 ≠ a :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun
        (measurable_fst.comp measurable_snd) (measurable_const : Measurable (fun _ : Ω × SpaceTime => a))).compl)).2
        (ae_of_all _ fun _ => ae_time_ne a)
    filter_upwards [hne] with p hne
    change (timeCut Ω a).indicator ({p | p.2.1 ≤ τ p.1}.indicator g.val) p = _
    by_cases hp : p ∈ timeCut Ω a
    · have hh : ¬ a ≤ p.2.1 := fun h => hne (hp.2.1.2.antisymm h)
      rw [indicator_of_mem hp]
      by_cases hτp : p.2.1 ≤ τ p.1
      · rw [indicator_of_mem (show p ∈ {p | p.2.1 ≤ τ p.1} from hτp), hg, if_neg (fun h => hh h.1)]
        rfl
      · exact indicator_of_notMem (show p ∉ {p : Ω × SpaceTime | p.2.1 ≤ τ p.1} from hτp) _
    · exact indicator_of_notMem hp _
  have hW₀ : W.walshProcess gτ a =ᵐ[P] 0 := by
    have hz : W.walshIntegral.integral (gτ.restrictTime a) = 0 := by
      simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 gτ gτ (gτ.restrictTime a)
        (hgZero.trans (ae_of_all _ fun _ => by simp))
    exact (W.walshProcess_ae_eq gτ a).trans (hz ▸ Lp.coeFn_zero ℝ 2 P)
  have hN₀ : ∀ᵐ ω ∂Q₀, N ⟨a, le_rfl, haT⟩ ω = 0 := by
    filter_upwards [hQ₀P.ae_le hW₀] with ω hw
    exact (hNa ω).trans hw
  have hgStop₀ (ω : Ω) (r : ℝ) (hr : τ ω < r) : k.crossRate gτ ω r = 0 := by
    simp [PredictableL2.crossRate, gτ, PredictableL2.restrict, hr.not_ge]
  have hCut : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)),
      d₀ z.1 * k.crossRate gτ z.1 z.2 ≠ 0 → δ ≤ A z.2 z.1 := by
    have ht : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)), z.2 ∈ Ioc a T :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with z hz hne
    have hd : d₀ z.1 ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hs : z.2 ≤ τ z.1 := le_of_not_gt fun h => hne (by rw [hgStop₀ z.1 z.2 h, mul_zero])
    exact hCap z.1 z.2 hd ⟨hz.1.le, hs⟩
  let BRate (z : Ω × ℝ) := d₀ z.1 * k.crossRate gτ z.1 z.2 / A z.2 z.1
  have hBRate : Integrable BRate (Q₀.prod (volume.restrict (Ioc a T))) :=
    k.integrable_selected_reciprocal_crossRate ha.le haT gτ hd₀ hdL hA hA₀ hAT hAm hδ hCut hEQ
  let ν := volume.restrict (Ioc a H)
  have hDom : Q₀.prod ν ≤ Q₀.prod (volume.restrict (Ioc a T)) :=
    Measure.le_iff.mpr fun S hS => by
      rw [Measure.prod_apply hS, Measure.prod_apply hS]
      exact lintegral_mono fun _ => Measure.restrict_mono (Ioc_subset_Ioc_right hHT) le_rfl _
  have hRaw : Integrable BRate (Q₀.prod ν) := hBRate.mono_measure hDom
  have hEqSlice (ω : Ω) (hω : ω ∈ E) (r : ℝ) (hr : r ∈ Ioo a H) :
      BRate (ω, r) = Rate (ω, r) := by
    have hrT : r ∈ Icc a T := ⟨hr.1.le, hr.2.le.trans hHT⟩
    by_cases hτr : r ≤ τ ω
    · have htRate : k.crossRate gτ ω r = ∫ x, ψ r x * σ ω r x * j ω r x := by
        unfold PredictableL2.crossRate
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          have ha' : (ω, r, x) ∉ timeCut Ω a := fun h => hr.1.not_ge h.2.1.2
          have hT' : (ω, r, x) ∈ timeCut Ω T := ⟨mem_univ _, ⟨ha.trans hr.1, hrT.2⟩, mem_univ _⟩
          change k.val (ω, r, x) * {p : Ω × SpaceTime | p.2.1 ≤ τ p.1}.indicator g.val (ω, r, x) = _
          rw [hk, indicator_of_mem (mem_compl ha'), indicator_of_mem hT',
            indicator_of_mem (show (ω, r, x) ∈ {p : Ω × SpaceTime | p.2.1 ≤ τ p.1} from hτr), hg,
            if_pos ⟨hr.1.le, hr.2⟩]
          change j ω r x * (ψ r x * σ ω r x) = _
          ring
      change d₀ ω * k.crossRate gτ ω r / A r ω =
        if r ≤ τ ω then (∫ x, ψ r x * σ ω r x * j ω r x) / M r ω else 0
      rw [if_pos hτr, htRate, (hMass ω hω).2 r hrT]
      exact mul_div_mul_left _ _ (hMass ω hω).1.ne'
    · simp [BRate, Rate, hτr, hgStop₀ ω r (lt_of_not_ge hτr)]
  have hAEtime : ∀ᵐ r ∂ν, r ∈ Ioo a H := by
    have hH : ∀ᵐ r : ℝ ∂volume, r ≠ H := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hH] with r hr hn
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hn⟩
  have hPair : ∀ᵐ z ∂Q₀.prod ν, z.1 ∈ E ∧ z.2 ∈ Ioo a H :=
    (Measure.ae_prod_iff_ae_ae ((measurable_fst (F.filtration.le a _ hE)).inter
      (measurable_snd measurableSet_Ioo))).2
      (hE₀.mono fun _ he => hAEtime.mono fun _ hr => ⟨he, hr⟩)
  have hCR : Integrable Rate (Q₀.prod ν) :=
    hRaw.congr (hPair.mono fun z hz => hEqSlice z.1 hz.1 z.2 hz.2)
  have hCrossEq : (fun ω => ∫ r in a..H, BRate (ω, r)) =ᵐ[Q₀] Cross := by
    filter_upwards [hE₀] with ω hω
    change (∫ r in a..H, BRate (ω, r)) = ∫ r in a..H, Rate (ω, r)
    rw [intervalIntegral.integral_of_le haH, intervalIntegral.integral_of_le haH]
    exact integral_congr_ae (hAEtime.mono (hEqSlice ω hω))
  have hCI : Integrable Cross Q₀ := by
    simpa only [Cross, intervalIntegral.integral_of_le haH] using hCR.integral_prod_left
  let top : Icc a T := ⟨H, haH, hHT⟩
  have hVpos (r : ℝ) (hr : r ∈ Icc a H) : ∀ᵐ ω ∂Q, 0 ≤ V' r ω := by
    filter_upwards [hQP.ae_le (hVe r hr), hQP.ae_le (hPos r hr)] with ω hve hp
    rw [hve]
    exact integral_nonneg_of_ae (hp.mono fun _ hx => mul_nonneg (heatFlow_nonneg_of_nonneg hφ₀ _ _) hx)
  have hJZero : ∀ᵐ ω ∂Q₀, J a ω = 0 :=
    hZero.mono fun ω hω =>
      (integral_congr_ae (hω.mono fun x hx => by change ψ a x * D ω a x = 0; rw [hx, mul_zero])).trans
        (integral_zero _ _)
  have hStopEq : (fun ω => V' (min H (τ ω)) ω) =ᵐ[Q₀]
      fun ω => N top ω + Source ω + Cross ω := by
    filter_upwards [hQ₀Q.ae_le (hStop top le_rfl), hJZero, hCrossEq] with ω h hs hc
    change V' (min H (τ ω)) ω = J a ω + N top ω + Source ω +
      (∫ r in a..H, BRate (ω, r)) at h
    rw [hs, zero_add, hc] at h
    exact h
  have hSurv : MeasurableSet {ω | H < τ ω} :=
    hτ.measurableSpace_le _ (hτ.measurableSet_gt' H)
  have hResult := integral_surviving_test_le_of_stopped_identity haT _ (E := E)
    (fun t : Icc a T => F.filtration.mono t.2.1 _ hE) hEQ V' J
    (fun ω => (hτI ω).1) (t := top) hSurv (hQP.ae_le hVc) hVpos (hQP.ae_le (hVe H ⟨haH, le_rfl⟩))
    N hN hN₀ hSI hCI hStopEq
  exact ⟨hCR, hCI, hResult.1, hResult.2⟩

end SBM
