import SBM.RegularizedReplayBracketEntropy
import SBM.RegularizedReplayCriticalLate
import SBM.CriticalEntropyLogGrowth
import SBM.CriticalSizeBiasReward

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2500000 in
/-- One full critical entropy step on the actual ordered replay.
The terminal size bias uses the physical total gap, normalized by
its fixed mass at the start of the unit frozen slab. -/
theorem RegularizedReplayState.frozen_entropy_log_reward
    {η a A : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 (a + 1) → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 (a + 1) → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a (a + 1), ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {mass₀ z K R Y : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 < z) (hK : 1 ≤ K) (hR : 0 < R)
    (hzK : z ≤ Real.exp (-(K / 2)) / K) (hηK : η ≤ (K ^ 5)⁻¹)
    (hMass₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x - V.field ω a x) = z)
    (hY₀ : ∀ᵐ ω ∂P, (∫ x, Real.exp (-(3 / 16 : ℝ) * x ^ 2) * V.field ω a x) ≤ Y)
    (hMom : ∀ᵐ ω ∂P, Integrable (fun x => x ^ 2 * (U.field ω a x - V.field ω a x)) ∧
      (∫ x, x ^ 2 * (U.field ω a x - V.field ω a x)) ≤ R * z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ))) {D C : ℝ}
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1) (hD : ∀ x, |deriv φ x| ≤ D)
    (hC : 0 ≤ C) (hΔB : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x))
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    (hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) :
    let Z (ω : Ω) := (∫ x, U.field ω (a + 1) x - V.field ω (a + 1) x) / z
    let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * Y) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
    (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 ≤
      ∫ ω, min K (Real.log (Z ω)) ∂likelihoodMeasure P Z := by
  intro Z c
  let μ := volume.restrict (Ioc (1 / 2 : ℝ) 1)
  let μ₀ := volume.restrict (Ioc (0 : ℝ) 1)
  let J := Icc (-1 : ℝ) 1
  let A (r : ℝ) (ω : Ω) := (∫ x, U.field ω (a + r) x - V.field ω (a + r) x) / z
  let p (r : ℝ) (ω : Ω) := (∫ x, φ x * (U.field ω (a + r) x - V.field ω (a + r) x)) / z
  let α (r : ℝ) (ω : Ω) := (∫ x, φ x ^ 2 *
    (regularizedCoeff η (U.field ω (a + r) x) - regularizedCoeff η (V.field ω (a + r) x)) ^ 2) / z ^ 2
  let y (r : ℝ) (ω : Ω) := ∫ x in J, V.field ω (a + r) x
  let B := ∫ ω, Z ω * min K (Real.log (max 1 (Z ω))) ∂P
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hμle : μ.prod P ≤ μ₀.prod P :=
    by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [Measure.prod_apply hs, Measure.prod_apply hs]
      have hSub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := fun _ h =>
        ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans_lt h.1, h.2⟩
      exact lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
  have hC₀ : 0 ≤ c := by dsimp only [c]; positivity
  obtain ⟨hRatio, hB₀, hAi, hClip⟩ := U.frozen_bracket_entropy hη ha hf hfI hBf V hInitU hInitV
    hSupU hSupV hPosU hPosV hOrd hmass₀ hz hK₀ hMass₀ hGap₀ hφ hφ₁ hφ₂ hΔ hφ₀ hφB hD hC hΔB
  have hClip' : ∀ᵐ r ∂μ, (∫ ω, A r ω * min K (Real.log (max 1 (A r ω))) ∂P) ≤ B + 4 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc] with r hr
    exact hClip r ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.1.le, hr.2⟩
  have ht : Measurable (fun w : (ℝ × Ω) × ℝ => (w.1.2, a + w.1.1, w.2)) :=
    measurable_fst.snd.prodMk ((measurable_const.add measurable_fst.fst).prodMk measurable_snd)
  have hu := (U.field_predictable.mono F.predictable_le le_rfl).comp ht
  have hv := (V.field_predictable.mono F.predictable_le le_rfl).comp ht
  have hφm := hφ.continuous.measurable
  have hAm : Measurable (uncurry A) :=
    ((hu.sub hv).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _
  have hpm : Measurable (uncurry p) :=
    (((hφm.comp measurable_snd).mul (hu.sub hv)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable.div_const _
  have hym : Measurable (uncurry y) :=
    (hv.stronglyMeasurable.integral_prod_right' (ν := volume.restrict J)).measurable
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have hαm : Measurable (uncurry α) :=
    (((hφm.comp measurable_snd).pow_const 2).mul (((hσ.comp hu).sub (hσ.comp hv)).pow_const 2))
      |>.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable.div_const _
  have hSpatial (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      Integrable (fun x : Ω × ℝ => U.field x.1 (a + r) x.2) (P.prod volume) ∧
      Integrable (fun x : Ω × ℝ => V.field x.1 (a + r) x.2) (P.prod volume) :=
    have hs : a + r ∈ Ioc 0 (a + 1) := ⟨ha.trans_le (le_add_of_nonneg_right hr.1), add_le_add_left hr.2 _⟩
    ⟨U.integrable_spatial_field hη hf hfI hBf hs.1 hSupU (fun ω x => hPosU ω _ x hs),
      V.integrable_spatial_field hη hf hfI hBf hs.1 hSupV (fun ω x => hPosV ω _ x hs)⟩
  have hSlice (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ∀ᵐ ω ∂P,
      (0 ≤ p r ω ∧ p r ω ≤ A r ω ∧ 0 ≤ y r ω) ∧
      (0 ≤ α r ω ∧ p r ω ^ 2 ≤ α r ω * (4 * y r ω + 2 * z * A r ω + 8 * η)) := by
    have hs : a + r ∈ Icc a (a + 1) := ⟨le_add_of_nonneg_right hr.1, add_le_add_left hr.2 _⟩
    filter_upwards [(hSpatial r hr).1.prod_right_ae, (hSpatial r hr).2.prod_right_ae, hOrd _ hs]
      with ω hi hj ho
    have hv₀ (x : ℝ) : 0 ≤ V.field ω (a + r) x :=
      hPosV ω _ x ⟨ha.trans_le hs.1, hs.2⟩
    have hG₀ (x : ℝ) : 0 ≤ U.field ω (a + r) x - V.field ω (a + r) x := sub_nonneg.mpr (ho x)
    have hUi : Measurable (U.field ω (a + r)) :=
      hu.comp (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => ((r, ω), x)))
    have hVi : Measurable (V.field ω (a + r)) :=
      hv.comp (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => ((r, ω), x)))
    have hpi := (hi.sub hj).bdd_mul hφm.aestronglyMeasurable
      ⟨1, fun x => (Real.norm_of_nonneg (hφ₀ x)).trans_le (hφB x)⟩
    have hp₀ : 0 ≤ p r ω := div_nonneg (integral_nonneg fun x => mul_nonneg (hφ₀ x) (hG₀ x)) hz.le
    have hpA : p r ω ≤ A r ω := div_le_div_of_nonneg_right
      (integral_mono hpi (hi.sub hj) (fun x => mul_le_of_le_one_left (hG₀ x) (hφB x))) hz.le
    refine ⟨⟨hp₀, hpA, integral_nonneg hv₀⟩, div_nonneg
      (integral_nonneg fun x => by positivity) (sq_nonneg _), ?_⟩
    have hTest := tested_gap_sq_le_bracket hUi hVi hφm hi hj hv₀ ho hφ₀ hφB hsupp hη
    have hNorm : z * A r ω = ∫ x, U.field ω (a + r) x - V.field ω (a + r) x := by
      unfold A
      exact mul_div_cancel₀ _ hz.ne' |> (by simpa only [mul_comm z] using ·)
    rw [show 2 * z * A r ω = 2 * (∫ x, U.field ω (a + r) x - V.field ω (a + r) x) from by
      rw [mul_assoc, hNorm]]
    simpa only [p, α, y, J, div_pow, div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right hTest (sq_nonneg z)
  have hSliceAE : ∀ᵐ r ∂μ, ∀ᵐ ω ∂P,
      (0 ≤ p r ω ∧ p r ω ≤ A r ω ∧ 0 ≤ y r ω) ∧
      (0 ≤ α r ω ∧ p r ω ^ 2 ≤ α r ω * (4 * y r ω + 2 * z * A r ω + 8 * η)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc] with r hr
    exact hSlice r ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.1.le, hr.2⟩
  have hOrder : ∀ᵐ w ∂μ.prod P, 0 ≤ p w.1 w.2 ∧ p w.1 w.2 ≤ A w.1 w.2 ∧ 0 ≤ y w.1 w.2 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const hpm).inter
      ((measurableSet_le hpm hAm).inter (measurableSet_le measurable_const hym)))).mpr
      (hSliceAE.mono fun _ hr => hr.mono fun _ hw => hw.1)
  have hBracket : ∀ᵐ w ∂μ.prod P,
      0 ≤ α w.1 w.2 ∧ p w.1 w.2 ^ 2 ≤ α w.1 w.2 * (4 * y w.1 w.2 + 2 * z * A w.1 w.2 + 8 * η) :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const hαm).inter
      (measurableSet_le (hpm.pow_const 2) (hαm.mul
        (((hym.const_mul 4).add (hAm.const_mul (2 * z))).add_const (8 * η)))))).mpr
        (hSliceAE.mono fun _ hr => hr.mono fun _ hw => hw.2)
  have hLower (q : ℝ) (hq : q ∈ Icc 1 K) : ∀ᵐ r ∂μ,
      c / (1 + q) - Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q)) ≤
        ∫ ω, p r ω * Real.exp (-(q * y r ω)) ∂P := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc] with r hr
    have hr' : a + r - a ∈ Icc (1 / 2 : ℝ) 1 := by
      rw [show a + r - a = r by ring]
      exact Ioc_subset_Icc_self hr
    have hU (ω : Ω) (t x : ℝ) (ht : t ∈ Ioc 0 (a + r)) : 0 ≤ U.field ω t x :=
      hPosU ω t x ⟨ht.1, ht.2.trans (add_le_add_left hr.2 _)⟩
    have hV (ω : Ω) (t x : ℝ) (ht : t ∈ Ioc 0 (a + r)) : 0 ≤ V.field ω t x :=
      hPosV ω t x ⟨ht.1, ht.2.trans (add_le_add_left hr.2 _)⟩
    have hO (t : ℝ) (ht : t ∈ Icc a (a + r)) : ∀ᵐ ω ∂P, ∀ x, V.field ω t x ≤ U.field ω t x :=
      hOrd t ⟨ht.1, ht.2.trans (add_le_add_left hr.2 _)⟩
    have h := U.frozen_critical_late_lower hη ha hr' hf hfI hBf V hInitU hInitV hSupU hSupV
      hU hV hO hmass₀ hz (zero_lt_one.trans_le hq.1) hR hMass₀ hGap₀ hY₀ hMom hφ.continuous
      hφ₁ hφ₀ hφB hcore
    dsimp only at h
    have hPair (ω : Ω) :
        (∫ x, (Icc (-1 : ℝ) 1).indicator (fun _ => q) x * V.field ω (a + r) x) = q * y r ω := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by by_cases hx : x ∈ J <;> simp [J, hx]
    simp_rw [hPair] at h
    simpa only [p, c, div_mul_eq_mul_div, mul_comm (Real.exp _)] using h
  have hRatio' := (lintegral_mono' hμle le_rfl).trans hRatio
  have hL := critical_entropy_log_growth p A y α hpm hAm hym hK hC₀ hz.le hzK hη hηK hB₀ hC
    hOrder hBracket (hAi.mono_measure hμle) hClip' hRatio' hLower
  have hZ₀ : 0 ≤ᵐ[P] Z := ((hSlice 1 ⟨zero_le_one, le_rfl⟩).mono fun _ hw => hw.1.1.trans hw.1.2.1)
  have hZI : Integrable Z P :=
    ((hSpatial 1 ⟨zero_le_one, le_rfl⟩).1.sub
      (hSpatial 1 ⟨zero_le_one, le_rfl⟩).2).integral_prod_left.div_const _
  have hZm : Measurable Z := hAm.comp (measurable_const.prodMk measurable_id)
  have hRwd := (critical_sizeBiased_clip_reward hZm hZI hZ₀ hK₀).2
  have hDen : 0 < 42 + 20 * C := by linarith [mul_nonneg (show (0 : ℝ) ≤ 20 by norm_num) hC]
  exact (sub_le_sub_right ((div_le_iff₀ hDen).mpr (by simpa only [mul_comm] using hL)) 1).trans hRwd

end SBM
