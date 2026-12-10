import SBM.RegularizedFrozenBackwardTest
import SBM.AbsorptionClosedHeatRegularity

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The backward heat pairing of the actual frozen field has zero drift.
The exact Walsh integrand uses the same supplied white noise. -/
theorem PrescribedRegularizedMildOn.exists_frozen_backward_heat
    {η a t T H : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t)
    (htH : t ≤ H) (htT : t ≤ T) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreeze : ∀ ω r x, a < r → b ω r x = 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    ∃ k : PredictableL2 F,
      (k.val = fun z => (if a ≤ z.2.1 ∧ z.2.1 < t then ψ z.2.1 z.2.2 else 0) *
        regularizedCoeff η (u z.1 z.2.1 z.2.2)) ∧
      ∀ᵐ ω ∂P, (∫ x, ψ t x * u ω t x) - (∫ x, ψ a x * u ω a x) =
        W.walshIntegral.integral k ω := by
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
  obtain ⟨k, hk, he⟩ := U.exists_frozen_backward_test hη ha hat htT hf hfI hb hbI hFreeze
    (hψ a (hat.trans htH)) (hψ t htH) (hψI a) (hψI t) (hψB a) (hψB t)
    (fun _ _ => 0) continuous_const (integrable_zero ℝ ℝ volume)
    (B := 0) (fun _ _ => by simp) (fun _ _ => by simp) J hJ hJ₀ hJt hJi hKernel (fun x => by
      rw [hRestart a t x hat htH, sub_self]
      simp [heatFlow])
  exact ⟨k, hk, he.mono fun ω hω => by simpa using hω⟩

/-- The expected backward heat pairing of the frozen ordered gap is
conserved and is bounded by its initial mass. -/
theorem PrescribedRegularizedMildOn.frozen_backward_heat_gap_mean_le
    {η a t T H z : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t)
    (htH : t ≤ H) (htT : t ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hcI : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreezeB : ∀ ω r x, a < r → b ω r x = 0)
    (hFreezeC : ∀ ω r x, a < r → c ω r x = 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    (hInit : ∀ᵐ ω ∂P, Integrable (fun x => u ω a x - v ω a x) ∧
      (∀ x, 0 ≤ u ω a x - v ω a x) ∧ (∫ x, u ω a x - v ω a x) ≤ z) :
    let Y (s : ℝ) (ω : Ω) := ∫ x, heatFlow φ (H - s) x * (u ω s x - v ω s x)
    Integrable (Y t) P ∧ (∫ ω, Y t ω ∂P) ≤ z := by
  intro Y
  let ψ (s : ℝ) := heatFlow φ (H - s)
  have hB (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)
  have hψ (s : ℝ) (x : ℝ) : |ψ s x| ≤ 1 := abs_heatFlow_le hφ.measurable hB _ _
  have hψm (s : ℝ) : Measurable (ψ s) := (measurable_heatFlow_pair hφ.measurable).comp
    (measurable_const.prodMk measurable_id)
  have hψI (s : ℝ) : Integrable (ψ s) := integrable_heatFlow_L1 hφI _
  obtain ⟨J, _, hJ⟩ := U.exists_frozen_backward_heat hη ha hat htH htT hf hfI hb hbI hFreezeB hφ hφI hB
  obtain ⟨K, _, hK⟩ := V.exists_frozen_backward_heat hη ha hat htH htT hf hfI hc hcI hFreezeC hφ hφI hB
  have hYm : Measurable (Y a) := by
    have hmap : Measurable (fun z : Ω × ℝ => (z.1, a, z.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hmu := (U.predictable.mono F.predictable_le le_rfl).comp hmap
    have hmv := (V.predictable.mono F.predictable_le le_rfl).comp hmap
    exact (((hψm a).comp measurable_snd).mul (hmu.sub hmv)).stronglyMeasurable.integral_prod_right'.measurable
  have hYBound : ∀ᵐ ω ∂P, 0 ≤ Y a ω ∧ Y a ω ≤ z := by
    filter_upwards [hInit] with ω hω
    have hYI : Integrable (fun x => ψ a x * (u ω a x - v ω a x)) :=
      hω.1.bdd_mul (hψm a).aestronglyMeasurable ⟨1, fun x => (Real.norm_eq_abs _).trans_le (hψ a x)⟩
    refine ⟨integral_nonneg fun x => mul_nonneg (heatFlow_nonneg_of_nonneg hφ₀ _ _) (hω.2.1 x), ?_⟩
    exact (integral_mono hYI hω.1 (fun x => (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hψ a x)) (hω.2.1 x)).trans_eq (one_mul _))).trans hω.2.2
  have hYI : Integrable (Y a) P := (integrable_const z).mono' hYm.aestronglyMeasurable
    (hYBound.mono fun ω hω => (Real.norm_of_nonneg hω.1).trans_le hω.2)
  have hAE : Y t =ᵐ[P] fun ω => Y a ω + W.walshIntegral.integral J ω - W.walshIntegral.integral K ω := by
    have ha' : a ∈ Icc 0 T := ⟨ha.le, hat.trans htT⟩
    have ht' : t ∈ Icc 0 T := ⟨ha.le.trans hat, htT⟩
    filter_upwards [hJ, hK,
      (U.test_integrable ha' (hψm a) (hψI a)).1, (V.test_integrable ha' (hψm a) (hψI a)).1,
      (U.test_integrable ht' (hψm t) (hψI t)).1, (V.test_integrable ht' (hψm t) (hψI t)).1] with
      ω hj hk hu₀ hv₀ hu₁ hv₁
    change (∫ x, ψ t x * u ω t x) - (∫ x, ψ a x * u ω a x) = _ at hj
    change (∫ x, ψ t x * v ω t x) - (∫ x, ψ a x * v ω a x) = _ at hk
    unfold Y
    change (∫ x, ψ t x * (u ω t x - v ω t x)) =
      (∫ x, ψ a x * (u ω a x - v ω a x)) + W.walshIntegral.integral J ω - W.walshIntegral.integral K ω
    simp_rw [mul_sub]
    rw [integral_sub hu₁ hv₁, integral_sub hu₀ hv₀]
    linarith
  have hJi : Integrable (W.walshIntegral.integral J : Ω → ℝ) P :=
    (Lp.memLp _).integrable (by norm_num)
  have hKi : Integrable (W.walshIntegral.integral K : Ω → ℝ) P :=
    (Lp.memLp _).integrable (by norm_num)
  refine ⟨((hYI.add hJi).sub hKi).congr hAE.symm, ?_⟩
  have hSub := integral_sub (hYI.add hJi) hKi
  simp only [Pi.add_apply] at hSub
  rw [integral_congr_ae hAE, hSub, integral_add hYI hJi,
    W.integral_walshIntegral_eq_zero J, W.integral_walshIntegral_eq_zero K, add_zero, sub_zero]
  simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
    integral_mono_ae hYI (integrable_const z) (hYBound.mono fun _ h => h.2)

end SBM
