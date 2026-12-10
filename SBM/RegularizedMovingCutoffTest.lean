import SBM.MovingHeatTestWeight
import SBM.RegularizedForcedBackwardTest

open Filter Function MeasureTheory Set
open scoped NNReal

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale
open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1800000 in
/-- The moving cutoff weak identity for a prescribed regularized field,
with one Walsh process over the entire testing interval. -/
theorem PrescribedRegularizedMildOn.exists_moving_cutoff_test_process
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    {ψ d : ℝ → ℝ → ℝ}
    (hψ : Continuous (fun p : SpaceTime => ψ p.1 p.2))
    (hd : Continuous (fun p : SpaceTime => d p.1 p.2))
    (hLap : Continuous (fun p : SpaceTime => deriv (deriv (ψ p.1)) p.2))
    (hDiff : ∀ r, ContDiff ℝ 2 (ψ r))
    (hTime : ∀ r x, HasDerivAt (fun s => ψ s x) (d r x) r)
    {B D L K R : ℝ} (hB : ∀ r x, |ψ r x| ≤ B) (hD : ∀ r x, |d r x| ≤ D)
    (hL : ∀ r x, |deriv (ψ r) x| ≤ L) (hK : ∀ r x, |deriv (deriv (ψ r)) x| ≤ K)
    (hSupport : ∀ r x, R < |x| → ψ r x = 0 ∧ d r x = 0 ∧ deriv (deriv (ψ r)) x = 0) :
    let G (r x : ℝ) := d r x + deriv (deriv (ψ r)) x / 2
    let J (r : ℝ) (ω : Ω) := ∫ x, ψ r x * u ω r x
    let S (ω : Ω) (r : ℝ) := ∫ x, ψ r x * b ω r x + G r x * u ω r x
    ∃ g : PredictableL2 F,
      g.val = (fun z => movingHeatTestMultiplier ψ a T z.2 *
        regularizedCoeff η (u z.1 z.2.1 z.2.2)) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (S ω) volume a T) ∧
      ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, J t ω = J a ω + W.walshProcess g t ω + ∫ r in a..t, S ω r := by
  intro G J S
  have hGc : Continuous (fun p : SpaceTime => G p.1 p.2) := hd.add (hLap.div_const _)
  have hFG (r x : ℝ) : |G r x| ≤ D + K / 2 := by
    refine (abs_add_le _ _).trans (add_le_add (hD r x) ?_)
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact div_le_div_of_nonneg_right (hK r x) (by norm_num)
  let A (x : ℝ) : ℝ := (Icc (-R) R).indicator (fun _ => D + K / 2) x
  have hAi : Integrable A := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  have hA (r x : ℝ) : |G r x| ≤ A x := by
    by_cases hx : x ∈ Icc (-R) R
    · rw [show A x = D + K / 2 from indicator_of_mem hx _]
      exact hFG r x
    · have hx' := lt_of_not_ge fun h => hx (abs_le.mp h)
      have he := hSupport r x hx'
      simp [A, hx, G, he.2.1, he.2.2]
  have hψc (r : ℝ) : Continuous (ψ r) := hψ.comp (continuous_const.prodMk continuous_id)
  have hψi (r : ℝ) : Integrable (ψ r) := by
    have hI : Integrable ((Icc (-R) R).indicator (fun _ => B)) (volume : Measure ℝ) :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by simp [Real.volume_Icc]))
    refine hI.mono' (hψc r).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx, Real.norm_eq_abs]
        exact hB r x
      · rw [indicator_of_notMem hx, (hSupport r x (lt_of_not_ge fun h => hx (abs_le.mp h))).1, norm_zero]
  have hGcN : Continuous (fun p : ℝ≥0 × ℝ => G p.1 p.2) :=
    hGc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hAt (t : ℝ) (ht : a ≤ t) (htT : t ≤ T) :
      ∃ g : PredictableL2 F,
        g.val = (fun z => movingHeatTestMultiplier ψ a t z.2 *
          regularizedCoeff η (u z.1 z.2.1 z.2.2)) ∧
        ∀ᵐ ω ∂P, J t ω - J a ω = W.walshIntegral.integral g ω + ∫ r in a..t, S ω r := by
    let H := movingHeatTestMultiplier ψ a t
    have hHm : Measurable H := hψ.measurable.indicator
      ((measurableSet_Ico.inter measurableSet_Ioi).prod MeasurableSet.univ)
    have hH₀ (p : SpaceTime) (hp : p.1 ≤ 0) : H p = 0 :=
      indicator_of_notMem (fun h => hp.not_gt h.1.2) _
    have hHt (p : SpaceTime) (hp : H p ≠ 0) : p.1 ≤ T := by
      by_contra! h
      exact hp (indicator_of_notMem (fun hz => (htT.trans h.le).not_gt hz.1.1.2) _)
    have hHi := integrable_sq_movingHeatTestMultiplier hψ.measurable ha.le ht hB
      (fun r x hx => (hSupport r x hx).1)
    have hFund (s v x : ℝ) (hsv : s ≤ v) :
        heatFlow (ψ v) (v - s) x = ψ s x + ∫ r in s..v, heatFlow (G r) (r - s) x :=
      heatFlow_moving_eq_add_integral_generator hψ hd hLap hDiff hTime hB hD hL hK hsv x
    have hKernel := testedHeatKernel_moving_identity ha.le ht
      (fun s _ v hv x => hFund s v x hv.1) (continuous_moving_heatFlow hGc hFG)
    have hRestart (x : ℝ) : heatFlow (ψ t) (t - a) x - ψ a x =
        ∫ r in a..t, heatFlow (G r.toNNReal) (r - a) x := by
      rw [hFund a t x ht, add_sub_cancel_left]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht] at hr
      change heatFlow (G r) (r - a) x = heatFlow (G r.toNNReal) (r - a) x
      rw [Real.coe_toNNReal r (ha.le.trans hr.1)]
    obtain ⟨g, hg, he⟩ := U.exists_forced_backward_test hη ha ht htT hf hfI hb hbI
      (hψc a) (hψc t) (hψi a) (hψi t) (hB a) (hB t) (fun r x => G r x) hGcN
      hAi (fun r => hA r) (fun r => hFG r) H hHm hH₀ hHt hHi hKernel hRestart
    refine ⟨g, hg, ?_⟩
    have hU := U.integrable_moving_pairing (a := a) (t := t) ha.le htT hGc.measurable hAi
      (fun p => hA p.1 p.2)
    filter_upwards [he, hbI.prod_right_ae, hU] with ω hw hbi hui
    have hSource := moving_heat_test_source_primitive hψ.measurable ha.le ht hB hbi
    let ν := volume.restrict (Ioc a t)
    have hbψ : Integrable (fun p : SpaceTime => ψ p.1 p.2 * b ω p.1 p.2) (ν.prod volume) := by
      have hi : Integrable (fun p : SpaceTime => ψ p.1 p.2 * b ω p.1 p.2)
          (intensity.restrict (Ioc a t ×ˢ (univ : Set ℝ))) :=
        (hbi.bdd_mul hψ.measurable.aestronglyMeasurable
          ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hB p.1 p.2⟩).integrableOn
      rwa [intensity_restrict_interval ha.le] at hi
    have hGTime : (∫ r in a..t, ∫ x, G r.toNNReal x * u ω r x) =
        ∫ r in a..t, ∫ x, G r x * u ω r x := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht] at hr
      change (∫ x, G r.toNNReal x * u ω r x) = _
      rw [Real.coe_toNNReal r (ha.le.trans hr.1)]
    have hSum : (∫ r in a..t, ∫ x, ψ r x * b ω r x) + (∫ r in a..t, ∫ x, G r x * u ω r x) =
        ∫ r in a..t, S ω r := by
      simp only [intervalIntegral.integral_of_le ht]
      rw [← integral_add hbψ.integral_prod_left hui.integral_prod_left]
      apply integral_congr_ae
      filter_upwards [hbψ.prod_right_ae, hui.prod_right_ae] with r hb' hu'
      exact (integral_add hb' hu').symm
    rw [hSource, hGTime] at hw
    linarith only [hw, hSum]
  obtain ⟨g, hg, _⟩ := hAt T haT le_rfl
  have hUS := U.integrable_moving_pairing (a := a) (t := T) ha.le le_rfl hGc.measurable hAi
    (fun p => hA p.1 p.2)
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [hbI.prod_right_ae, hUS] with ω hbi hui
    have hbi' : Integrable (fun p : SpaceTime => ψ p.1 p.2 * b ω p.1 p.2)
        (intensity.restrict (Ioc a T ×ˢ (univ : Set ℝ))) :=
      (hbi.bdd_mul hψ.measurable.aestronglyMeasurable
        ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hB p.1 p.2⟩).integrableOn
    rw [intensity_restrict_interval ha.le] at hbi'
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le haT).2
      (hbi'.add hui).integral_prod_left
  · intro t ht
    obtain ⟨k, hk, he⟩ := hAt t ht.1 ht.2
    have hCap : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≠ t :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun
        (measurable_fst.comp measurable_snd) (measurable_const : Measurable (fun _ : Ω × SpaceTime => t))).compl)).2
        (ae_of_all _ fun _ => ae_time_ne t)
    have hCut : (g.restrictTime t).val =ᵐ[noiseProductMeasure P] k.val := by
      filter_upwards [hCap] with z hz
      change (timeCut Ω t).indicator g.val z = _
      rw [hg, hk]
      by_cases hp : z.2.1 ∈ Ioc 0 t
      · have hpT : z.2.1 < t := lt_of_le_of_ne hp.2 hz
        rw [indicator_of_mem (show z ∈ timeCut Ω t from ⟨mem_univ _, hp, mem_univ _⟩)]
        by_cases hza : a ≤ z.2.1
        · have hcut : ∀ v, z.2.1 < v → z.2 ∈ (Ico a v ∩ Ioi 0) ×ˢ (univ : Set ℝ) :=
            fun v hv => ⟨⟨⟨hza, hv⟩, hp.1⟩, mem_univ _⟩
          simp only [movingHeatTestMultiplier, indicator_of_mem (hcut T (hpT.trans_le ht.2)),
            indicator_of_mem (hcut t hpT)]
        · simp [movingHeatTestMultiplier, hza]
      · rw [indicator_of_notMem (show z ∉ timeCut Ω t from fun h => hp h.2.1)]
        have hn : z.2 ∉ (Ico a t ∩ Ioi 0) ×ˢ (univ : Set ℝ) :=
          fun h => hp ⟨h.1.2, h.1.1.2.le⟩
        simp [movingHeatTestMultiplier, indicator_of_notMem hn]
    have hW : W.walshIntegral.integral (g.restrictTime t) = W.walshIntegral.integral k := by
      simpa only [one_smul, zero_smul, add_zero] using
        W.walshIntegral.linear 1 0 k k (g.restrictTime t) (hCut.trans (ae_of_all _ fun _ => by simp))
    filter_upwards [he, W.walshProcess_ae_eq g t] with ω hw hgw
    change W.walshProcess g t ω = W.walshIntegral.integral (g.restrictTime t) ω at hgw
    rw [hW] at hgw
    linarith only [hw, hgw]

end SBM
