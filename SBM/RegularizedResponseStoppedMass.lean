import SBM.RegularizedResponseMassProcess
import SBM.FrozenSharedStoppedIntervalTest
import SBM.FrozenStoppedExpectedTest
import SBM.StoppedTestSourceBudget
import SBM.FrozenReciprocalRateIntegrability

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2150000 in
/-- A stopped mass process with the actual mixed Walsh coefficient
has a nonnegative continuous version and a uniform finite
expected mass before applying the quantitative Gronwall bound. -/
theorem WhiteNoise.exists_response_mass_on_shared_stop
    (W : WhiteNoise F) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (g k : PredictableL2 F)
    (hg₀ : ∀ p, p.2.1 ∈ Ioc 0 a → g.val p = 0)
    (hk₀ : ∀ p, p.2.1 ∈ Ioc 0 a → k.val p = 0)
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {L : ℝ} (hdB : ∀ ω, ‖d ω‖ ≤ L)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ ω, 0 ≤ D T ω) (hDT : (∫ ω, D T ω ∂P) = 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hDnoise : ∀ t ∈ Icc a T, D t =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k t ω)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτI : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ)
    (hCap : ∀ ω r, d ω ≠ 0 → r ∈ Icc a (τ ω) → δ ≤ D r ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    (J : ℝ → Ω → ℝ) (S : Field Ω)
    (hSm : Measurable (fun p : Ω × SpaceTime => S p.1 p.2.1 p.2.2))
    (hSI : Integrable (fun p : Ω × SpaceTime => S p.1 p.2.1 p.2.2) (P.prod intensity))
    {B : ℝ} (hB : 0 ≤ B)
    (hBudget : ∀ᵐ ω ∂(likelihoodMeasure P (D T))[|E], (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ B)
    (hRI : ∀ᵐ ω ∂P, IntervalIntegrable (fun r => ∫ x, S ω r x) volume a T)
    (hJ : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, J t ω = J a ω + W.walshProcess g t ω +
      ∫ r in a..t, ∫ x, S ω r x)
    (hPos : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, 0 ≤ J t ω) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let gτ := g.restrict {z | z.2.1 ≤ τ z.1}
      (F.predictable_throughStoppingTime hτ (fun ω => ha.trans (hτI ω).1))
    let R (z : Ω × ℝ) := d z.1 * k.crossRate gτ z.1 z.2 / D z.2 z.1
    (∀ᵐ ω ∂Q₀, J a ω = 0) →
    ∃ V : ℝ → Ω → ℝ,
      (∀ᵐ ω ∂Q₀, ContinuousOn (V · ω) (Icc a T) ∧ ∀ t ∈ Icc a T, 0 ≤ V t ω) ∧
      (∀ t ∈ Icc a T, V t =ᵐ[Q₀] J t) ∧
      Integrable R (Q₀.prod (volume.restrict (Ioc a T))) ∧
      ∀ t ∈ Icc a T, let H (ω : Ω) := V (min t (τ ω)) ω
        Integrable H Q₀ ∧
        (∫ ω, H ω ∂Q₀) ≤ B + ∫ r in Ioc a t, (∫ ω, R (ω, r) ∂Q₀) := by
  intro Q Q₀ gτ R hJ₀
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ hD₀) hDT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQ₀P := hQ₀Q.trans hQP
  let S' (ω : Ω) (r : ℝ) := ∫ x, S ω r x
  obtain ⟨V, N, hVc, hVe, hN, hNa, hStop⟩ :=
    W.exists_interval_tested_version_on_frozen_stop ha haT g k hk₀ hd hdB hD hD₀ hDT hDm
      hDnoise hτ hτI hδ hCap haT J (J a) S' hRI hJ
  have hCapR : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)),
      d z.1 * k.crossRate gτ z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1 := by
    have hTime : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)), z.2 ∈ Ioc a T :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hTime] with z hz hne
    have hd' : d z.1 ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hbefore : z.2 ≤ τ z.1 := by
      by_contra! hn
      apply hne
      have hz : k.crossRate gτ z.1 z.2 = 0 := by
        simp [PredictableL2.crossRate, gτ, PredictableL2.restrict, hn.not_ge]
      rw [hz, mul_zero]
    exact hCap z.1 z.2 hd' ⟨hz.1.le, hbefore⟩
  have hRI := k.integrable_selected_reciprocal_crossRate ha haT gτ hd hdB hD hD₀ hDT hDm hδ hCapR hEQ
  have hVpos (t : ℝ) (ht : t ∈ Icc a T) : ∀ᵐ ω ∂Q₀, 0 ≤ V t ω := by
    filter_upwards [hQ₀P.ae_le (hVe t ht), hQ₀P.ae_le (hPos t ht)] with ω hw hp
    exact hw.symm ▸ hp
  have hVall := ae_nonneg_continuousOn_of_nonneg_slices haT V (hQ₀P.ae_le hVc) hVpos
  have hN' := martingale_cond_initial_event hEQ (fun t : Icc a T => F.filtration.mono t.2.1 _ hE) hN
  have hG₀ : (gτ.restrictTime a).val =ᵐ[noiseProductMeasure P] 0 := by
    apply ae_of_all
    intro p
    change (timeCut Ω a).indicator ({z | z.2.1 ≤ τ z.1}.indicator g.val) p = _
    by_cases hp : p ∈ timeCut Ω a
    · rw [indicator_of_mem hp]
      by_cases hpt : p.2.1 ≤ τ p.1
      · rw [indicator_of_mem (show p ∈ {z | z.2.1 ≤ τ z.1} from hpt), hg₀ p hp.2.1]
        rfl
      · exact indicator_of_notMem (show p ∉ {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} from hpt) _
    · exact indicator_of_notMem hp _
  have hW₀ : W.walshProcess gτ a =ᵐ[P] 0 := by
    have hz : W.walshIntegral.integral (gτ.restrictTime a) = 0 := by
      simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 gτ gτ (gτ.restrictTime a)
        (hG₀.trans (ae_of_all _ fun _ => by simp))
    exact (W.walshProcess_ae_eq gτ a).trans (hz ▸ Lp.coeFn_zero ℝ 2 P)
  have hN₀ : ∀ᵐ ω ∂Q₀, N ⟨a, le_rfl, haT⟩ ω = 0 := by
    filter_upwards [hQ₀P.ae_le hW₀] with ω hw
    exact (hNa ω).trans hw
  have hVcQ : ∀ᵐ ω ∂Q₀, ContinuousOn (V · ω) (Icc a T) := hQ₀P.ae_le hVc
  refine ⟨V, hVcQ.and hVall, fun t ht => hQ₀P.ae_le (hVe t ht), hRI, ?_⟩
  intro t ht H
  let t' : Icc a T := ⟨t, ht⟩
  let b (ω : Ω) := ∫ r in a..t, if r ≤ τ ω then S' ω r else 0
  let ν := (volume : Measure ℝ).restrict (Ioc a t)
  let q (ω : Ω) := ∫ r, R (ω, r) ∂ν
  have hDom : Q₀.prod ν ≤ Q₀.prod (volume.restrict (Ioc a T)) :=
    Measure.le_iff.mpr fun A hA => by
      rw [Measure.prod_apply hA, Measure.prod_apply hA]
      exact lintegral_mono fun _ => Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl _
  have hRt := hRI.mono_measure hDom
  have hQi : Integrable q Q₀ := hRt.integral_prod_left
  have hbBudget : ∀ᵐ ω ∂Q₀, (∫ p in Ioc a t ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ B := by
    filter_upwards [hBudget, hQ₀P.ae_le hSI.prod_right_ae] with ω hb hω
    exact (setIntegral_mono_set hω.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
      (Set.prod_mono (Ioc_subset_Ioc_right ht.2) le_rfl).eventuallyLE).trans hb
  have hb := integrable_stopped_source_of_path_budget hQ₀P ha ht.1 zero_le_one
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl) S hSm hSI hbBudget
    (fun _ _ => 1) measurable_const (fun _ _ => abs_one.le)
  have hb' : Integrable b Q₀ ∧ (∀ᵐ ω ∂Q₀, |b ω| ≤ B) := by
    simpa only [b, S', one_mul, abs_one, one_mul] using hb
  have hEq : H =ᵐ[Q₀] fun ω => N t' ω + b ω + q ω := by
    filter_upwards [hQ₀Q.ae_le (hStop t' ht.2), hJ₀] with ω he h0
    change H ω = J a ω + N t' ω + b ω + (∫ r in a..t, R (ω, r)) at he
    rw [h0, zero_add, intervalIntegral.integral_of_le ht.1] at he
    exact he
  have hNi := hN'.integrable t'
  have hHi := ((hNi.add hb'.1).add hQi).congr hEq.symm
  have hNmean : (∫ ω, N t' ω ∂Q₀) = 0 := by
    have hh := hN'.setIntegral_eq (i := ⟨a, le_rfl, haT⟩) (j := t') ht.1
      (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hh
    exact hh.symm.trans ((integral_congr_ae hN₀).trans (integral_zero _ _))
  have hBmean : (∫ ω, b ω ∂Q₀) ≤ B := by
    have hh := integral_mono_ae hb'.1 (integrable_const B) (hb'.2.mono fun ω h => (le_abs_self _).trans h)
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hh
  refine ⟨hHi, ?_⟩
  calc
    _ = (∫ ω, N t' ω + b ω ∂Q₀) + ∫ ω, q ω ∂Q₀ :=
      (integral_congr_ae hEq).trans (integral_add (hNi.add hb'.1) hQi)
    _ ≤ _ := by
      have he : (∫ ω, N t' ω + b ω ∂Q₀) = (∫ ω, N t' ω ∂Q₀) + ∫ ω, b ω ∂Q₀ :=
        integral_add hNi hb'.1
      rw [he, hNmean, zero_add]
      have hF : (∫ ω, q ω ∂Q₀) = ∫ r in Ioc a t, (∫ ω, R (ω, r) ∂Q₀) :=
        (integral_prod _ hRt).symm.trans (integral_prod_symm _ hRt)
      rw [hF]
      exact add_le_add_right hBmean _

end SBM
