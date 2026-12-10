import SBM.RegularizedForcedBackwardTest
import SBM.FrozenBackwardWalshProcess

open Filter Function MeasureTheory Set
open scoped NNReal

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1500000 in
/-- A single backward heat pairing increment includes the actual
direct forcing tested by the moving heat kernel. -/
theorem PrescribedRegularizedMildOn.exists_forced_backward_heat_increment
    {η a t T H : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t)
    (htH : t ≤ H) (htT : t ≤ T) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    ∃ k : PredictableL2 F,
      (k.val = fun z => (if a ≤ z.2.1 ∧ z.2.1 < t then ψ z.2.1 z.2.2 else 0) *
        regularizedCoeff η (u z.1 z.2.1 z.2.2)) ∧
      ∀ᵐ ω ∂P, (∫ x, ψ t x * u ω t x) - (∫ x, ψ a x * u ω a x) =
        W.walshIntegral.integral k ω + ∫ p,
          (if a ≤ p.1 ∧ p.1 < t then ψ p.1 p.2 else 0) * b ω p.1 p.2 ∂intensity := by
  intro ψ
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hψm : Measurable (fun p : SpaceTime => ψ p.1 p.2) :=
    (measurable_heatFlow_pair hφ.measurable).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hψ (s : ℝ) (hs : s ≤ H) : Continuous (ψ s) :=
    (continuousOn_heatFlow_closed hφ hB).comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨sub_nonneg.mpr hs, mem_univ x⟩)
  have hψB (s x : ℝ) : |ψ s x| ≤ B := abs_heatFlow_le hφ.measurable hB _ _
  have hψI (s : ℝ) : Integrable (ψ s) := integrable_heatFlow_L1 hφI _
  let J (z : SpaceTime) := if a ≤ z.1 ∧ z.1 < t then ψ z.1 z.2 else 0
  have hJ : Measurable J := Measurable.ite
    ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_const))
    hψm measurable_const
  have hJ₀ (p : SpaceTime) (hp : p.1 ≤ 0) : J p = 0 := by
    simp [J, show ¬ a ≤ p.1 from fun H => ha.not_ge (H.trans hp)]
  have hJt (p : SpaceTime) (hp : J p ≠ 0) : p.1 ≤ T := by
    by_contra H
    exact hp (by simp [J, show ¬ p.1 < t from fun hpt => H (hpt.le.trans htT)])
  have hJi : Integrable (fun p => J p ^ 2) intensity := by
    let ν := volume.restrict (Ico a t)
    haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ico]⟩
    have hi (s : ℝ) : Integrable (fun x => ψ s x ^ 2) := by
      refine ((hψI s).abs.const_mul B).mono'
        ((hψm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (hψB s x) (abs_nonneg _)
    have hProd : Integrable (fun p : SpaceTime => ψ p.1 p.2 ^ 2) (ν.prod volume) := by
      apply (integrable_prod_iff (hψm.pow_const 2).aestronglyMeasurable).2
      refine ⟨ae_of_all _ hi, ?_⟩
      apply (integrable_const (B * ∫ x, |φ x|)).mono'
        (hψm.pow_const 2).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      refine ae_of_all _ fun s => ?_
      have h := integral_mono (hi s).norm ((hψI s).abs.const_mul B) fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, pow_two]
        exact mul_le_mul_of_nonneg_right (hψB s x) (abs_nonneg _)
      rw [integral_const_mul] at h
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact h.trans (mul_le_mul_of_nonneg_left (integral_abs_heatFlow_le hφI (H - s)) hB₀)
    have hm : MeasurableSet (Ico a t ×ˢ (univ : Set ℝ)) := measurableSet_Ico.prod MeasurableSet.univ
    have he : (fun p => J p ^ 2) =
        (Ico a t ×ˢ (univ : Set ℝ)).indicator (fun p : SpaceTime => ψ p.1 p.2 ^ 2) := by
      funext p
      by_cases hp : a ≤ p.1 ∧ p.1 < t
      · have hm' : p ∈ Ico a t ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
        simp only [J, if_pos hp, indicator_of_mem hm']
      · have hm' : p ∉ Ico a t ×ˢ (univ : Set ℝ) := fun h => hp h.1
        simp only [J, if_neg hp, indicator_of_notMem hm', zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    apply Integrable.mono_measure _ Measure.restrict_le_self
    rw [he, integrable_indicator_iff hm, IntegrableOn]
    change Integrable _ (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Ico a t ×ˢ (univ : Set ℝ)))
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hProd
  have hRestart (s r x : ℝ) (hs : s ≤ r) (hr : r ≤ H) :
      heatFlow (ψ r) (r - s) x = ψ s x := by
    unfold ψ
    rw [heatFlow_semigroup hφ.measurable hB (sub_nonneg.mpr hs) (sub_nonneg.mpr hr)]
    rw [show r - s + (H - r) = H - s by ring]
  have hKernel (z : SpaceTime) :
      testedHeatKernel (ψ t) t z - testedHeatKernel (ψ a) a z - J z =
        ∫ s in a..t, testedHeatKernel (fun _ : ℝ => (0 : ℝ)) s.toNNReal z := by
    have hZero (s : ℝ) : testedHeatKernel (fun _ : ℝ => (0 : ℝ)) s.toNNReal z = 0 := by
      simp [testedHeatKernel, heatFlow]
    simp_rw [hZero]
    rw [intervalIntegral.integral_zero]
    by_cases hza : z.1 < a
    · have hzt := hza.trans_le hat
      by_cases hz : 0 < z.1
      · simp [testedHeatKernel, hz, hza, hzt, J, hza.not_ge,
          hRestart z.1 t z.2 hzt.le htH, hRestart z.1 a z.2 hza.le (hat.trans htH)]
      · simp [testedHeatKernel, hz, J, hza.not_ge]
    · have haz := le_of_not_gt hza
      by_cases hzt : z.1 < t
      · simp [testedHeatKernel, ha.trans_le haz, hza, hzt, J, haz, hRestart z.1 t z.2 hzt.le htH]
      · simp [testedHeatKernel, hza, hzt, J]
  obtain ⟨k, hk, he⟩ := U.exists_forced_backward_test hη ha hat htT hf hfI hb hbI
    (hψ a (hat.trans htH)) (hψ t htH) (hψI a) (hψI t) (hψB a) (hψB t)
    (fun _ _ => 0) continuous_const (integrable_zero ℝ ℝ volume)
    (B := 0) (fun _ _ => by simp) (fun _ _ => by simp) J hJ hJ₀ hJt hJi hKernel (fun x => by
      rw [hRestart a t x hat htH, sub_self]
      simp [heatFlow])
  exact ⟨k, hk, he.mono fun ω hω => by simpa only [J, intervalIntegral.integral_zero, integral_zero, zero_mul, zero_add, add_zero] using hω⟩

set_option maxHeartbeats 2000000 in
/-- The same backward heat test over a positive-time interval is a
single Walsh process plus the directly tested source primitive. -/
theorem PrescribedRegularizedMildOn.exists_forced_backward_heat_process
    {η a H T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H) (hHT : H ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    let Y (s : ℝ) (ω : Ω) := ∫ x, ψ s x * u ω s x
    let R (ω : Ω) (s : ℝ) := ∫ x, ψ s x * b ω s x
    ∃ g : PredictableL2 F,
      (∀ p, g.val p = if a ≤ p.2.1 ∧ p.2.1 < H then
        ψ p.2.1 p.2.2 * regularizedCoeff η (u p.1 p.2.1 p.2.2) else 0) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (R ω) volume a H) ∧
      ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, Y t ω = Y a ω + W.walshProcess g t ω + ∫ r in a..t, R ω r := by
  intro ψ Y R
  let c (p : Ω × SpaceTime) := ψ p.2.1 p.2.2 * regularizedCoeff η (u p.1 p.2.1 p.2.2)
  obtain ⟨g, hg, _⟩ := U.exists_forced_backward_heat_increment hη ha haH le_rfl hHT hf hfI hb hbI hφ hφI hB
  have hG (p : Ω × SpaceTime) : g.val p = if a ≤ p.2.1 ∧ p.2.1 < H then c p else 0 := by
    rw [hg]
    change (if a ≤ p.2.1 ∧ p.2.1 < H then ψ p.2.1 p.2.2 else 0) * _ = _
    by_cases hp : a ≤ p.2.1 ∧ p.2.1 < H
    · simp only [if_pos hp, c]
    · simp only [if_neg hp, zero_mul]
  have hψ : Measurable (fun p : SpaceTime => ψ p.1 p.2) :=
    (measurable_heatFlow_pair hφ.measurable).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hAbs (p : SpaceTime) : |ψ p.1 p.2| ≤ B := abs_heatFlow_le hφ.measurable hB _ _
  have hFor (ω : Ω) (hω : Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity) :
      Integrable (fun p : SpaceTime => ψ p.1 p.2 * b ω p.1 p.2) intensity :=
    hω.bdd_mul hψ.aestronglyMeasurable ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hAbs p⟩
  have hForce (t : ℝ) (hat : a ≤ t) :
      ∀ᵐ ω ∂P, IntervalIntegrable (R ω) volume a t ∧
      (∫ p, (if a ≤ p.1 ∧ p.1 < t then ψ p.1 p.2 else 0) * b ω p.1 p.2 ∂intensity) =
        ∫ r in a..t, R ω r := by
    filter_upwards [hbI.prod_right_ae] with ω hω
    have hi := hFor ω hω
    have hμ := intensity_restrict_interval (s := a) (t := t) ha.le
    have hiI := hi.integrableOn (s := Ioc a t ×ˢ (univ : Set ℝ))
    rw [IntegrableOn, hμ] at hiI
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hat).2 hiI.integral_prod_left, ?_⟩
    have he : (fun p : SpaceTime => (if a ≤ p.1 ∧ p.1 < t then ψ p.1 p.2 else 0) * b ω p.1 p.2)
        =ᵐ[intensity] (Ioc a t ×ˢ (univ : Set ℝ)).indicator (fun p => ψ p.1 p.2 * b ω p.1 p.2) := by
      have hnot (r : ℝ) : ∀ᵐ p : SpaceTime ∂intensity, p.1 ≠ r := by
        rw [intensity_eq_prod]
        exact Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_le (ae_iff.mpr (by simp : volume {q : ℝ | ¬ q ≠ r} = 0)))
      filter_upwards [hnot a, hnot t] with p hpa hpt
      by_cases hp : a ≤ p.1 ∧ p.1 < t
      · have hp' : p ∈ Ioc a t ×ˢ (univ : Set ℝ) := ⟨⟨lt_of_le_of_ne hp.1 hpa.symm, hp.2.le⟩, mem_univ _⟩
        simp only [if_pos hp, indicator_of_mem hp']
      · have hp' : p ∉ Ioc a t ×ˢ (univ : Set ℝ) := fun h => hp ⟨h.1.1.le, lt_of_le_of_ne h.1.2 hpt⟩
        simp only [if_neg hp, zero_mul, indicator_of_notMem hp']
    rw [integral_congr_ae he, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), hμ,
      integral_prod _ hiI, intervalIntegral.integral_of_le hat]
  refine ⟨g, hG, (hForce H haH).mono fun _ h => h.1, ?_⟩
  intro t ht
  obtain ⟨k, hk, hEq⟩ := U.exists_forced_backward_heat_increment hη ha ht.1 ht.2
    (ht.2.trans hHT) hf hfI hb hbI hφ hφI hB
  have hk' (p : Ω × SpaceTime) : k.val p = if a ≤ p.2.1 ∧ p.2.1 < t then c p else 0 := by
    rw [hk]
    change (if a ≤ p.2.1 ∧ p.2.1 < t then ψ p.2.1 p.2.2 else 0) * _ = _
    by_cases hp : a ≤ p.2.1 ∧ p.2.1 < t
    · simp only [if_pos hp, c]
    · simp only [if_neg hp, zero_mul]
  have hW := W.walshProcess_of_frozen_backward ha ht.2 g k c hG hk'
  filter_upwards [hEq, hW, hForce t ht.1] with ω hEq hW hb
  change Y t ω - Y a ω = _ at hEq
  rw [← hW, hb.2] at hEq
  linarith

end SBM
