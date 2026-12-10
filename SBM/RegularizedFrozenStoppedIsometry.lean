import SBM.RegularizedFrozenReplayDensity
import SBM.FrozenGapStoppedCrossRate
import SBM.WalshWeightedCompensatedIsometry
import SBM.WalshStoppedProcess
import SBM.FrozenConditionalLikelihood

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

open private WhiteNoise.walshIntegral_restrictTime_stop_ae_agrees from SBM.WalshStoppedProcess
open private ae_time_ne from SBM.RegularizedWeakMartingale

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2200000 in
/-- Deterministic tests of the actual lower frozen field, stopped at
the gap cutoff, have the exact compensated Walsh second moment under
the gap likelihood. The same cutoff may be used for all the weights. -/
theorem RegularizedReplayState.frozen_stopped_weighted_isometry
    {η a T Bf A₀ : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f) (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hSupU : ∀ ω q y, 0 < q → (q, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → U.control ω q y = 0)
    (hSupV : ∀ ω q y, 0 < q → (q, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → V.control ω q y = 0)
    (hPosU : ∀ ω q x, q ∈ Ioc 0 T → 0 ≤ U.field ω q x)
    (hPosV : ∀ ω q x, q ∈ Ioc 0 T → 0 ≤ V.field ω q x)
    (hOrder : ∀ q ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, V.field ω q x ≤ U.field ω q x)
    (k g : PredictableL2 F)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (U.field p.1 p.2.1 p.2.2) -
        regularizedCoeff η (V.field p.1 p.2.1 p.2.2))))
    (w : SpaceTime → ℝ) (c : ℝ → ℝ) {C B : ℝ} (hC : 0 ≤ C)
    (hc : Measurable c) (hc₀ : ∀ q, 0 ≤ c q) (hcC : ∀ q, c q ≤ C) (hw : ∀ z, |w z| ≤ c z.1)
    (hwₐ : ∀ z, z.1 ∈ Ioo 0 a → w z = 0)
    (hwm : Measurable w) (hwI : Integrable (fun z => w z ^ 2) intensity)
    (hwcell : ∀ r ∈ Icc a T, ∀ s ∈ Icc r T,
      (∫ z in Ioc r s ×ˢ (univ : Set ℝ), w z ^ 2 ∂intensity) ≤ B * (s - r))
    (hg : g.val = fun p => w p.2 * regularizedCoeff η (V.field p.1 p.2.1 p.2.2))
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {L : ℝ} (hdL : ∀ ω, ‖d ω‖ ≤ L)
    (hd₀ : ∀ ω, 0 ≤ d ω)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ ω, 0 ≤ D T ω) (hMean : (∫ ω, D T ω ∂P) = 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hDnoise : ∀ q ∈ Icc a T, D q =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k q ω)
    (hDgap : ∀ q ∈ Ioc a T, ∀ᵐ ω ∂P, d ω ≠ 0 →
      D q ω = d ω * ∫ x, U.field ω q x - V.field ω q x)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτB : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ) (hCap : ∀ ω r, r ∈ Icc a (τ ω) → δ ≤ D r ω) :
    let Q := likelihoodMeasure P (D T)
    let F' : Filtration (Icc a T) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    let X := g.restrict {z | z.2.1 ≤ τ z.1}
      (F.predictable_throughStoppingTime hτ (fun ω => ha.le.trans (hτB ω).1))
    ∃ A : ℝ → Ω → ℝ, A a = 0 ∧
      (∀ r ∈ Icc a T, StronglyMeasurable[F.filtration r] (A r)) ∧
      (∀ r ∈ Icc a T, ∀ s ∈ Icc r T, ∀ ω, |A s ω - A r ω| ≤ C / 2 * (s - r)) ∧
      (∀ t ∈ Icc a T, A t =ᵐ[Q] fun ω => ∫ r in a..t, d ω * k.crossRate X ω r / D r ω) ∧
      (∀ᵐ ω ∂Q, |A T ω| ≤ ∫ r in a..T, c r / 2) ∧
      (∀ t, ∀ᵐ ω ∂Q, t ≤ τ ω → W.walshProcess X t ω = W.walshProcess g t ω) ∧
      Martingale (fun r : Icc a T => W.walshProcess X r - A r) F' Q ∧
      (∀ E : Set Ω, MeasurableSet[F.filtration a] E → Q E ≠ 0 →
        Integrable (fun ω => (W.walshProcess X T ω - A T ω) ^ 2) (Q[|E]) ∧
        (∫ ω, (W.walshProcess X T ω - A T ω) ^ 2 ∂Q[|E]) =
          ∫ ω, X.crossEnergy X T ω - X.crossEnergy X a ω ∂Q[|E]) := by
  intro Q F' X
  have hτ₀ (ω : Ω) : 0 ≤ τ ω := ha.le.trans (hτB ω).1
  let S : Set (Ω × SpaceTime) := {z | z.2.1 ≤ τ z.1}
  have hS := F.predictable_throughStoppingTime hτ hτ₀
  let w' : Ω × SpaceTime → ℝ := fun p => if p ∈ S then w p.2 else 0
  let v : Ω × SpaceTime → ℝ := S.indicator
    (fun p => regularizedCoeff η (V.field p.1 p.2.1 p.2.2))
  have hCoeff : Continuous (regularizedCoeff η) :=
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub
      continuous_const
  have hVpred : Measurable[F.predictable] v :=
    (hCoeff.measurable.comp V.field_predictable).indicator hS
  have hv := hVpred.mono F.predictable_le le_rfl
  have hXw : X.val = fun p => w' p * regularizedCoeff η (V.field p.1 p.2.1 p.2.2) := by
    funext p
    change S.indicator g.val p = _
    rw [hg]
    by_cases hp : p ∈ S <;> simp [w', hp]
  have hXv : X.val = fun p => w p.2 * v p := by
    funext p
    rw [hXw]
    by_cases hp : p ∈ S <;> simp [w', v, hp]
  have hs (q : ℝ) (hq : q ∈ Ioc a T) :
      ∀ᵐ ω ∂P, Integrable (fun x => U.field ω q x - V.field ω q x) := by
    have hiU := U.integrable_spatial_field hη hf hfI hBf (ha.trans hq.1) hSupU
      (fun ω x => hPosU ω q x ⟨ha.trans hq.1, hq.2⟩)
    have hiV := V.integrable_spatial_field hη hf hfI hBf (ha.trans hq.1) hSupV
      (fun ω x => hPosV ω q x ⟨ha.trans hq.1, hq.2⟩)
    filter_upwards [hiU.prod_right_ae, hiV.prod_right_ae] with ω hu hv
    exact hu.sub hv
  have hDmh := (hDm T ⟨haT, le_rfl⟩).mono
    (sup_le_sup (MeasurableSpace.comap_mono (F.filtration.le T)) le_rfl) le_rfl
  obtain ⟨hCut, hRate⟩ := stopped_gap_crossRate_bounds hη ha.le U.field V.field k X hk w' c hc hc₀
    (fun p => by by_cases hp : p ∈ S <;> simp [w', hp, hw, hc₀]) hXw
    (fun q hq => (hOrder q ⟨hq.1.le, hq.2⟩).mono fun ω ho x =>
      ⟨hPosV ω q x ⟨ha.trans hq.1, hq.2⟩, ho x⟩)
    hs (hd.mono (F.filtration.le a)).measurable hd₀ hDmh (hD.integrable T) hD₀ hMean
    hDgap τ hδ hCap (fun ω q x hq => by simp [w', S, hq.not_ge])
  have hK0 (p : Ω × SpaceTime) (hp : p.2.1 ∈ Ioc 0 a) : k.val p = 0 := by
    rw [hk, indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using
      (show p ∈ timeCut Ω a from ⟨mem_univ _, hp, mem_univ _⟩))]
  have hDS : Martingale (fun s : Icc a T => D s) F' P :=
    ⟨fun s => hD.adapted s, fun s t hst => hD.condExp_ae_eq hst⟩
  obtain ⟨A, hAa, hAm, hAl, hAeq, hN⟩ := W.exists_frozenGap_Lipschitz_compensation ha.le haT X k
    hK0 hd hdL hD₀ hMean hDm hDnoise hδ (div_nonneg hC (by norm_num)) hCut hDS
      (hRate.mono fun z hz => hz.trans (div_le_div_of_nonneg_right (hcC _) (by norm_num)))
  have hD₂ : MemLp (D T) 2 P := by
    have hW := W.memLp_walshProcess k T
    have hdW : MemLp (fun ω => d ω * W.walshProcess k T ω) 2 P := by
      apply (hW.const_mul L).mono
        (((hd.mono (F.filtration.le a)).aestronglyMeasurable).mul hW.aestronglyMeasurable)
      exact ae_of_all _ fun ω => by
        change ‖d ω * W.walshProcess k T ω‖ ≤ ‖L * W.walshProcess k T ω‖
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right ((hdL ω).trans (le_abs_self L)) (norm_nonneg _)
    exact ((memLp_const (1 : ℝ)).add hdW).ae_eq (hDnoise T ⟨haT, le_rfl⟩).symm
  obtain ⟨M, hM, hVm⟩ := V.moments T
  have hVm4 (p : SpaceTime) (hp : p.1 ∈ Ioc a T) :
      Integrable (fun ω => v (ω, p) ^ 4) P ∧ (∫ ω, v (ω, p) ^ 4 ∂P) ≤ M := by
    have hle (ω : Ω) : v (ω, p) ^ 4 ≤ V.field ω p.1 p.2 ^ 2 := by
      by_cases hw : (ω, p) ∈ S
      · rw [show v (ω, p) = _ from indicator_of_mem hw _]
        simpa only [← pow_mul, Nat.reduceMul] using pow_le_pow_left₀ (sq_nonneg _)
          (regularizedCoeff_sq_le hη (hPosV ω p.1 p.2 ⟨ha.trans hp.1, hp.2⟩)) 2
      · rw [show v (ω, p) = 0 from indicator_of_notMem hw _, zero_pow (by decide)]
        exact sq_nonneg _
    have hMeas : Measurable (fun ω => v (ω, p) ^ 4) :=
      (hv.comp (measurable_id.prodMk measurable_const)).pow_const _
    have hI := (hVm p hp.2).1.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle ω)
    exact ⟨hI, (integral_mono hI (hVm p hp.2).1 hle).trans (hVm p hp.2).2⟩
  have hXZero : (X.restrictTime a).val =ᵐ[noiseProductMeasure P] 0 := by
    have hne : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≠ a :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun
        (measurable_fst.comp measurable_snd) (measurable_const : Measurable (fun _ : Ω × SpaceTime => a))).compl)).mpr
        (ae_of_all _ fun _ => ae_time_ne a)
    filter_upwards [hne] with p hpa
    change (timeCut Ω a).indicator X.val p = _
    by_cases hp : p ∈ timeCut Ω a
    · rw [indicator_of_mem hp, hXv]
      change w p.2 * v p = 0
      rw [hwₐ p.2 ⟨hp.2.1.1, lt_of_le_of_ne hp.2.1.2 hpa⟩, zero_mul]
    · exact indicator_of_notMem hp _
  have hXa : W.walshProcess X a =ᵐ[P] 0 := by
    have hZ : W.walshIntegral.integral (X.restrictTime a) = 0 := by
      simpa only [zero_smul, add_zero] using
        W.walshIntegral.linear 0 0 X X (X.restrictTime a) (hXZero.trans (ae_of_all _ fun _ => by simp))
    exact (W.walshProcess_ae_eq X a).trans (hZ ▸ Lp.coeFn_zero ℝ 2 P)
  have hAc : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hAb : ∀ᵐ ω ∂Q, |A T ω| ≤ ∫ r in a..T, c r / 2 := by
    let ν : Measure ℝ := volume.restrict (Ioc a T)
    letI : IsProbabilityMeasure Q :=
      likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ hD₀) hMean
    let β : Ω × ℝ → ℝ := fun z => d z.1 * k.crossRate X z.1 z.2 /
      (if z.2 ≤ T then D z.2 z.1 else 0)
    have hβ : Measurable β :=
      (((hd.mono (F.filtration.le a)).measurable.comp measurable_fst).mul
        (k.measurable_crossRate X)).div hDmh
    have hTime : ∀ᵐ z ∂Q.prod ν, z.2 ∈ Ioc a T :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
    have hr : ∀ᵐ z ∂Q.prod ν, |β z| ≤ c z.2 / 2 := by
      filter_upwards [hRate, hTime] with z h hz
      simpa only [β, if_pos hz.2] using h
    have hSlice := (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hβ.abs ((hc.comp measurable_snd).div_const 2))).1 hr
    have hi : Integrable (fun q => c q / 2) ν :=
      (integrable_const (C / 2)).mono' (hc.div_const 2).aestronglyMeasurable
        (ae_of_all _ fun q => by
          rw [Real.norm_of_nonneg (div_nonneg (hc₀ q) (by norm_num))]
          exact div_le_div_of_nonneg_right (hcC q) (by norm_num))
    filter_upwards [hSlice, hAeq T ⟨haT, le_rfl⟩] with ω hω he
    rw [he, intervalIntegral.integral_of_le haT, intervalIntegral.integral_of_le haT]
    have he' : (fun r => d ω * k.crossRate X ω r / D r ω) =ᵐ[ν] fun r => β (ω, r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc a T)] with r hr
      simp [β, hr.2]
    rw [integral_congr_ae he']
    have hβm : Measurable (fun r => β (ω, r)) := hβ.comp (measurable_const.prodMk measurable_id)
    have hβi : Integrable (fun r => β (ω, r)) ν := hi.mono' hβm.aestronglyMeasurable
      (hω.mono fun r h => by simpa only [Real.norm_eq_abs] using h)
    exact abs_integral_le_integral_abs.trans (integral_mono_ae hβi.abs hi hω)
  refine ⟨A, hAa, hAm, hAl, hAeq, hAb, fun t => hAc.ae_le
    (WhiteNoise.walshIntegral_restrictTime_stop_ae_agrees W hτ hτ₀ g t), hN, ?_⟩
  intro E hE hEQ
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ hD₀) hMean
  have hDTm := ((hD.adapted T).mono (F.filtration.le T)).measurable
  obtain ⟨L', hLm, hL₀, hL₂, hLMean, hLQ⟩ :=
    exists_likelihoodMeasure_cond_density hDTm hD₂ hD₀ hMean (F.filtration.le a _ hE) hEQ
  have hn := martingale_cond_initial_event hEQ
    (fun r : Icc a T => F.filtration.mono r.2.1 _ hE) hN
  rw [← hLQ] at hn ⊢
  exact W.compensated_walsh_weighted_isometry X ha.le haT hLm hL₀ hL₂ hLMean
    w hwm hwI v hv hXv hM (ae_of_all _ fun p hp _ => hVm4 p hp) hwcell
    hXa A (by funext ω; exact congrFun hAa ω) hAm hAl hn

end SBM
