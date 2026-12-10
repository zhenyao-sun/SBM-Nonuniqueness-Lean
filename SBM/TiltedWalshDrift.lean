import SBM.TiltedWalshCompensation
import SBM.WalshCrossRate
import SBM.WalshApproximation
import SBM.PredictableContinuousControl

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem integrable_prod_likelihoodMeasure_of_bounded
    {I : Type} [MeasurableSpace I] {ν : Measure I} [SFinite ν]
    {L : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    {f : Ω × I → ℝ} (hf : Integrable f (P.prod ν)) :
    Integrable f ((likelihoodMeasure P L).prod ν) := by
  have hQ : likelihoodMeasure P L ≤ ENNReal.ofReal M • P := by
    rw [likelihoodMeasure, ← withDensity_const]
    exact withDensity_mono (hLb.mono fun _ h => ENNReal.ofReal_le_ofReal h)
  have hprod : (likelihoodMeasure P L).prod ν ≤ (ENNReal.ofReal M • P).prod ν := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.prod_apply hS, Measure.prod_apply hS]
    exact lintegral_mono' hQ le_rfl
  rw [Measure.prod_smul_left] at hprod
  have hscaled := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hM) ENNReal.ofReal_ne_top).mpr hf
  exact hscaled.mono_measure hprod

private theorem ae_eq_in_intervalIntegral_of_ae_eq {Q : Measure Ω} [SFinite Q]
    {B : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hBi : Integrable (uncurry B) (Q.prod (volume.restrict (Ioc (0 : ℝ) t))))
    (hsX : X s =ᵐ[Q] fun ω => ∫ r in (0 : ℝ)..s, B ω r)
    (htX : X t =ᵐ[Q] fun ω => ∫ r in (0 : ℝ)..t, B ω r) :
    (X t - X s) =ᵐ[Q] fun ω => ∫ r in s..t, B ω r := by
  filter_upwards [hBi.prod_right_ae, hsX, htX] with ω hω h₁ h₂
  change IntegrableOn (B ω) (Ioc (0 : ℝ) t) volume at hω
  have ht' : IntervalIntegrable (B ω) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).2 hω
  have hs' : IntervalIntegrable (B ω) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hω.mono_set (Ioc_subset_Ioc_right hst))
  change X t ω - X s ω = _
  rw [h₂, h₁, intervalIntegral.integral_interval_sub_left ht' hs']

/-- Under an affine Walsh likelihood, the Walsh integral corrected by
the reciprocal-density cross energy is a martingale. This is the
martingale part of the change of measure for the stopped bump. -/
theorem WhiteNoise.exists_affineLikelihood_walshDrift_all
    (W : WhiteNoise F) (k : PredictableL2 F) (a T : ℝ) {L : Ω → ℝ}
    (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1) {M : ℝ} (hM : 0 < M)
    (hLb : ∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ M)
    (hD : ∀ t ∈ Icc (0 : ℝ) T, (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] P[L | F.filtration t]) :
    ∃ Y : ℝ → Ω → ℝ, ∃ k' : PredictableL2 F,
      (∀ t, Y t =ᵐ[P] W.walshProcess k t) ∧
      k'.val = (fun z => if z.2.1 ∈ Ioc 0 T then
        (a / max (1 / 2) (1 + a * Y z.2.1 z.1)) * k.val z else 0) ∧
      ∀ g : PredictableL2 F,
        Martingale (fun t : Icc (0 : ℝ) T => W.walshProcess g t - k'.crossEnergy g t)
        (F.intervalFiltration T) (likelihoodMeasure P L) := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨Y, hYm, hYe, hYc⟩ := W.exists_continuous_walshProcess k
  let D (ω : Ω) (t : ℝ) := 1 + a * Y (max 0 t) ω
  have hDm : Measurable (uncurry D) := by
    have hYj : Measurable (uncurry (fun r ω => Y (max 0 r) ω)) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω => (hYc ω).comp (continuous_const.max continuous_id))
        (fun t => (hYm _ (le_max_left _ _)).mono (F.filtration.le _) le_rfl)
    exact measurable_const.add ((hYj.comp measurable_swap).const_mul a)
  have hDce (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (fun ω => D ω t) =ᵐ[P] P[L | F.filtration t] := by
    have heq : (fun ω => D ω t) =ᵐ[P] fun ω => 1 + a * W.walshProcess k t ω :=
      (hYe t).mono fun ω h => by simp only [D, max_eq_right ht.1, h]
    exact heq.trans (hD t ht)
  have hDlo (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ∀ᵐ ω ∂P, (1 / 2 : ℝ) ≤ D ω t := by
    have h := condExp_mono (m := F.filtration t) (integrable_const (1 / 2 : ℝ)) hLi (hLb.mono fun _ h => h.1)
    rw [condExp_const (F.filtration.le t)] at h
    filter_upwards [hDce t ht, h] with ω hω h₀
    exact hω ▸ h₀
  let mult (z : Ω × SpaceTime) := if z.2.1 ∈ Ioc 0 T then a / max (1 / 2) (D z.1 z.2.1) else 0
  have hmult : Measurable[F.predictable] mult := by
    have hc (ω : Ω) : Continuous (fun t => a / max (1 / 2) (D ω t)) := by
      have hD' : Continuous (D ω) := continuous_const.add
        (continuous_const.mul ((hYc ω).comp (continuous_const.max continuous_id)))
      exact continuous_const.div (continuous_const.max hD') (fun r =>
        (lt_of_lt_of_le (by norm_num : 0 < (1 / 2 : ℝ)) (le_max_left _ _)).ne')
    have hm (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
        Measurable[F.filtration r] (fun ω => a / max (1 / 2) (D ω r)) := by
      letI : MeasurableSpace Ω := F.filtration r
      have hy := hYm r hr.1
      have hD' : Measurable (fun ω => D ω r) := by
        simpa only [D, max_eq_right hr.1] using measurable_const.add (hy.const_mul a)
      exact measurable_const.div (measurable_const.max hD')
    simpa only [mult, mul_one] using F.predictable_continuousControl (s := 0) (T := T) le_rfl
      (fun t ω => a / max (1 / 2) (D ω t)) (fun _ => 1) hm
      (fun ω => (hc ω).continuousOn) measurable_const
  have hb (z : Ω × SpaceTime) : |mult z| ≤ 2 * |a| := by
    by_cases hz : z.2.1 ∈ Ioc 0 T
    · have hp : 0 < max (1 / 2) (D z.1 z.2.1) := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le (le_max_left _ _)
      change |if z.2.1 ∈ Ioc 0 T then a / max (1 / 2) (D z.1 z.2.1) else 0| ≤ _
      rw [if_pos hz, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (1 / 2 : ℝ) (D z.1 z.2.1)) (abs_nonneg a)]
    · simp only [mult, if_neg hz, abs_zero]
      positivity
  let k' : PredictableL2 F :=
    { val := fun z => mult z * k.val z
      predictable := hmult.mul k.predictable
      squareIntegrable := by
        apply ((k.squareIntegrable.norm).const_mul (2 * |a|)).mono'
          (((hmult.mul k.predictable).mono F.predictable_le le_rfl).aestronglyMeasurable)
        exact Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs (mult z)]
          exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _) }
  refine ⟨Y, k', hYe, ?_, ?_⟩
  · funext z
    by_cases hz : z.2.1 ∈ Ioc 0 T
    · simp only [k', mult, D, if_pos hz, max_eq_right hz.1.le]
    · simp only [k', mult, if_neg hz, zero_mul]
  · intro g
    let V (t : ℝ) := k'.crossEnergy g t
    change Martingale (fun t : Icc (0 : ℝ) T => W.walshProcess g t - V t) (F.intervalFiltration T) Q
    refine W.martingale_walshProcess_sub_under_affineLikelihood k g a T hL hLi hL₀ hmean
      (hLb.mono fun _ h => h.2) hD V
      (fun t _ => (k'.measurable_crossEnergy g t).stronglyMeasurable)
      (fun t _ => (integrable_likelihoodMeasure_of_bounded hL hL₀ (hLb.mono fun _ h => h.2)
        (k'.integrable_crossEnergy g t)).1) ?_
    intro s hs t ht hst A hA
    let β := k'.crossRate g
    let γ := k.crossRate g
    have hβi {r q : ℝ} (hr : 0 ≤ r) :
        Integrable (uncurry β) (Q.prod (volume.restrict (Ioc r q))) :=
      integrable_prod_likelihoodMeasure_of_bounded hM (hLb.mono fun _ h => h.2)
        (k'.integrable_crossRate g hr)
    have hβce {t : ℝ} (ht : 0 ≤ t) : V t =ᵐ[Q] fun ω => ∫ r in (0 : ℝ)..t, β ω r :=
      (k'.crossEnergy_ae_eq_integral_crossRate g ht).filter_mono hQP.ae_le
    have hβV := ae_eq_in_intervalIntegral_of_ae_eq hs.1 hst (hβi (q := t) le_rfl) (hβce hs.1) (hβce ht.1)
    have hγce := ae_eq_in_intervalIntegral_of_ae_eq hs.1 hst (k.integrable_crossRate g (t := t) le_rfl)
      (k.crossEnergy_ae_eq_integral_crossRate g hs.1) (k.crossEnergy_ae_eq_integral_crossRate g ht.1)
    let ν : Measure ℝ := volume.restrict (Ioc s t)
    have hident (r : ℝ) (hr : r ∈ Ioc s t) : ∀ᵐ ω ∂P, D ω r * β ω r = a * γ ω r := by
      have hrT : r ∈ Ioc 0 T := ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩
      filter_upwards [hDlo r ⟨hrT.1.le, hrT.2⟩] with ω hω
      have hn : D ω r ≠ 0 := (lt_of_lt_of_le (by norm_num : 0 < (1 / 2 : ℝ)) hω).ne'
      have hfun : (fun y => k'.val (ω, r, y) * g.val (ω, r, y)) =
          fun y => (a / D ω r) * (k.val (ω, r, y) * g.val (ω, r, y)) := by
        funext y
        simp only [k', mult, if_pos hrT, max_eq_right hω, mul_assoc]
      change D ω r * (∫ y, k'.val (ω, r, y) * g.val (ω, r, y)) = a * ∫ y, k.val (ω, r, y) * g.val (ω, r, y)
      rw [hfun, integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ hn]
    have hidentProd : (fun z : Ω × ℝ => D z.1 z.2 * β z.1 z.2) =ᵐ[P.prod ν]
        fun z => a * γ z.1 z.2 := by
      have hm := measurableSet_eq_fun (hDm.mul (k'.measurable_crossRate g)) ((k.measurable_crossRate g).const_mul a)
      exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hident r hr))
    have hiP := ((k.integrable_crossRate g hs.1).const_mul a).congr hidentProd.symm
    have hiSlice := (k'.integrable_crossRate g (t := t) hs.1).prod_left_ae
    have hLβ : ∀ᵐ r ∂ν, Integrable (fun ω => L ω * β ω r) P := by
      filter_upwards [hiSlice] with r hr
      exact (integrable_likelihoodMeasure_of_bounded hL hL₀ (hLb.mono fun _ h => h.2) hr).2
    have htransport := setIntegral_drift_likelihoodMeasure F.filtration hL hLi hL₀ hmean hst hA β D
      (fun r hr => (k'.measurable_crossRate_eval g (hs.1.trans_lt hr.1)).stronglyMeasurable)
      hLβ (fun r hr => hDce r ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩) (hβi hs.1) hiP
    calc
      _ = _ := integral_congr_ae (hβV.filter_mono (ae_mono Measure.restrict_le_self))
      _ = ∫ ω in A, (∫ r in s..t, D ω r * β ω r) ∂P := htransport
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [(Measure.ae_ae_of_ae_prod hidentProd).filter_mono (ae_mono Measure.restrict_le_self),
          hγce.filter_mono (ae_mono Measure.restrict_le_self)] with ω hω hγ
        rw [show k.crossEnergy g t ω - k.crossEnergy g s ω = ∫ r in s..t, γ ω r from hγ,
          intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst, ← integral_const_mul]
        exact integral_congr_ae hω

/-- The simultaneous affine-likelihood drift specialized to one Walsh test. -/
theorem WhiteNoise.exists_affineLikelihood_walshDrift
    (W : WhiteNoise F) (k g : PredictableL2 F) (a T : ℝ) {L : Ω → ℝ}
    (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1) {M : ℝ} (hM : 0 < M)
    (hLb : ∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ M)
    (hD : ∀ t ∈ Icc (0 : ℝ) T, (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] P[L | F.filtration t]) :
    ∃ Y : ℝ → Ω → ℝ, ∃ k' : PredictableL2 F,
      (∀ t, Y t =ᵐ[P] W.walshProcess k t) ∧
      k'.val = (fun z => if z.2.1 ∈ Ioc 0 T then
        (a / max (1 / 2) (1 + a * Y z.2.1 z.1)) * k.val z else 0) ∧
      Martingale (fun t : Icc (0 : ℝ) T => W.walshProcess g t - k'.crossEnergy g t)
        (F.intervalFiltration T) (likelihoodMeasure P L) := by
  obtain ⟨Y, k', hY, hk', hM⟩ :=
    W.exists_affineLikelihood_walshDrift_all k a T hL hLi hL₀ hmean hM hLb hD
  exact ⟨Y, k', hY, hk', hM g⟩

end SBM
