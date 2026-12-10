import SBM.RegularizedReplayConditionalBracket
import SBM.RegularizedReplayConditionalLate
import SBM.CriticalParabolicBracket
import SBM.CriticalEntropyLogGrowth
import SBM.CriticalSizeBiasReward

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2500000 in
/-- The conditional critical entropy reward on a physical replay slab.
The terminal likelihood uses the actual total gap, divided by its
random initial mass on the given start event. -/
theorem RegularizedReplayState.frozen_conditional_entropy_log_reward
    {η a m A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hm : 0 < m) (center : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 (a + m) → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 (a + m) → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a (a + m), ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hStart : ∀ ω ∈ E, δ ≤ ∫ x, U.field ω a x - V.field ω a x)
    {mass₀ z K R Y : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 ≤ z) (hK : 1 ≤ K) (hR : 0 < R)
    (hzK : z ≤ Real.exp (-(K / 2)) / K) (hηK : η / Real.sqrt m ≤ (K ^ 5)⁻¹)
    (hMass₀ : ∀ᵐ ω ∂P[|E], (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P[|E], (∫ x, U.field ω a x - V.field ω a x) / m ≤ z)
    (hY₀ : ∀ᵐ ω ∂P[|E],
      (∫ x, Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt m) ^ 2) *
        V.field ω a x) / m ≤ Y)
    (hMom : ∀ᵐ ω ∂P[|E],
      let g (x : ℝ) := (U.field ω a (center + Real.sqrt m * x) -
        V.field ω a (center + Real.sqrt m * x)) / Real.sqrt m
      Integrable (fun x => x ^ 2 * g x) ∧ (∫ x, x ^ 2 * g x) ≤ R * ∫ x, g x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφI : Integrable φ) {C : ℝ}
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1)
    (hC : 0 ≤ C) (hΔB : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x))
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    (hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) :
    let Q := P[|E]
    let gap (ω : Ω) := ∫ x, U.field ω a x - V.field ω a x
    let w := E.indicator (fun ω => (gap ω)⁻¹)
    let Z (ω : Ω) := w ω * ∫ x, U.field ω (a + m) x - V.field ω (a + m) x
    let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * Y) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
    (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 ≤
      ∫ ω, min K (Real.log (Z ω)) ∂likelihoodMeasure Q Z := by
  intro Q gap w Z c
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  have hEQ : ∀ᵐ ω ∂Q, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  let μ := volume.restrict (Ioc (1 / 2 : ℝ) 1)
  let μ₀ := volume.restrict (Ioc (0 : ℝ) 1)
  let J := Icc (center - Real.sqrt m) (center + Real.sqrt m)
  let ψ (x : ℝ) := φ ((x - center) / Real.sqrt m)
  let N (r : ℝ) (ω : Ω) := w ω * ∫ x, U.field ω (a + m * r) x - V.field ω (a + m * r) x
  let p (r : ℝ) (ω : Ω) := w ω * ∫ x, ψ x * (U.field ω (a + m * r) x - V.field ω (a + m * r) x)
  let α (r : ℝ) (ω : Ω) := m * (w ω ^ 2 * ∫ x, ψ x ^ 2 *
    (regularizedCoeff η (U.field ω (a + m * r) x) - regularizedCoeff η (V.field ω (a + m * r) x)) ^ 2)
  let y (r : ℝ) (ω : Ω) := (∫ x in J, V.field ω (a + m * r) x) / m
  let B := ∫ ω, Z ω * min K (Real.log (max 1 (Z ω))) ∂Q
  let ξ := η / Real.sqrt m
  have hξ : 0 ≤ ξ := div_nonneg hη (Real.sqrt_nonneg _)
  have haT : a ≤ a + m := le_add_of_nonneg_right hm.le
  have hs₁ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : a + m * r ∈ Icc a (a + m) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hm.le hr.1),
      add_le_add_left (mul_le_of_le_one_right hm.le hr.2) _⟩
  have hGap := U.exists_frozen_conditional_gap_mass hη ha haT hf hfI hBf V
    hSupU hSupV hPosU hPosV hOrd hE hEP hδ hStart
  obtain ⟨hw, hwB, _⟩ := hGap
  have hwm : Measurable w := hw.measurable.mono (F.filtration.le a) le_rfl
  have hwN (ω : Ω) : ‖w ω‖ ≤ δ⁻¹ := (Real.norm_of_nonneg (hwB ω).1).trans_le (hwB ω).2
  have hWG : ∀ᵐ ω ∂Q, w ω * gap ω = 1 := hEQ.mono fun ω he => by
    change E.indicator (fun ω => (gap ω)⁻¹) ω * gap ω = 1
    rw [indicator_of_mem he, inv_mul_cancel₀ (hδ.trans_le (hStart ω he)).ne']
  have hψ₀ (x : ℝ) : 0 ≤ ψ x := hφ₀ _
  have hψB (x : ℝ) : ψ x ≤ 1 := hφB _
  obtain ⟨hψ, hψI, hψ₂, hΔ, ⟨D, hD⟩, hCurv, hψs⟩ := critical_parabolic_test hφ hm center hΔB hsupp
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hμle : μ.prod Q ≤ μ₀.prod Q := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.prod_apply hs, Measure.prod_apply hs]
    have hSub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := fun _ h =>
      ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans_lt h.1, h.2⟩
    exact lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
  have hC₀ : 0 ≤ c := by dsimp only [c]; positivity
  obtain ⟨hRatio, hB₀, hAi, hClip⟩ := U.frozen_conditional_bracket_entropy hη ha hm hf hfI hBf
    V hInitU hInitV hSupU hSupV hPosU hPosV hOrd hE hEP hδ hStart hmass₀ hK₀ hC hMass₀
    hψ hψI hψ₂ hΔ hψ₀ hψB hD hCurv
  have hClip' : ∀ᵐ r ∂μ, (∫ ω, N r ω * min K (Real.log (max 1 (N r ω))) ∂Q) ≤ B + 4 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc] with r hr
    simpa only [N, B, Z, mul_one] using
      hClip r ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.1.le, hr.2⟩
  have ht : Measurable (fun w : (ℝ × Ω) × ℝ => (w.1.2, a + m * w.1.1, w.2)) :=
    measurable_fst.snd.prodMk (((measurable_fst.fst.const_mul m).const_add a).prodMk measurable_snd)
  have hu := (U.field_predictable.mono F.predictable_le le_rfl).comp ht
  have hv := (V.field_predictable.mono F.predictable_le le_rfl).comp ht
  have hψm := hψ.continuous.measurable
  have hNm : Measurable (uncurry N) := (hwm.comp measurable_snd).mul
    ((hu.sub hv).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hpm : Measurable (uncurry p) := (hwm.comp measurable_snd).mul
    (((hψm.comp measurable_snd).mul (hu.sub hv)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have hym : Measurable (uncurry y) :=
    (hv.stronglyMeasurable.integral_prod_right' (ν := volume.restrict J)).measurable.div_const m
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have hαm : Measurable (uncurry α) := (((hwm.comp measurable_snd).pow_const 2).mul
    ((((hψm.comp measurable_snd).pow_const 2).mul (((hσ.comp hu).sub (hσ.comp hv)).pow_const 2))
      |>.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable)).const_mul m
  have hSpatial (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      Integrable (fun x : Ω × ℝ => U.field x.1 (a + m * r) x.2) (P.prod volume) ∧
      Integrable (fun x : Ω × ℝ => V.field x.1 (a + m * r) x.2) (P.prod volume) :=
    have hs : a + m * r ∈ Ioc 0 (a + m) := ⟨ha.trans_le (hs₁ r hr).1, (hs₁ r hr).2⟩
    ⟨U.integrable_spatial_field hη hf hfI hBf hs.1 hSupU (fun ω x => hPosU ω _ x hs),
      V.integrable_spatial_field hη hf hfI hBf hs.1 hSupV (fun ω x => hPosV ω _ x hs)⟩
  have hSlice (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ∀ᵐ ω ∂Q,
      (0 ≤ p r ω ∧ p r ω ≤ N r ω ∧ 0 ≤ y r ω) ∧
      (0 ≤ α r ω ∧ p r ω ^ 2 ≤ α r ω * (4 * y r ω + 2 * z * N r ω + 8 * ξ)) := by
    have hs := hs₁ r hr
    filter_upwards [hQP.ae_le (hSpatial r hr).1.prod_right_ae, hQP.ae_le (hSpatial r hr).2.prod_right_ae,
      hQP.ae_le (hOrd _ hs), hGap₀, hWG] with ω hi hj ho hgap hwg
    have hv₀ (x : ℝ) : 0 ≤ V.field ω (a + m * r) x :=
      hPosV ω _ x ⟨ha.trans_le hs.1, hs.2⟩
    have hUi : Measurable (U.field ω (a + m * r)) :=
      hu.comp (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => ((r, ω), x)))
    have hVi : Measurable (V.field ω (a + m * r)) :=
      hv.comp (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => ((r, ω), x)))
    let g := ∫ x, U.field ω (a + m * r) x - V.field ω (a + m * r) x
    have hg : 0 ≤ g := integral_nonneg (fun x => sub_nonneg.mpr (ho x))
    have hgz : g / m ≤ z * (w ω * g) := by
      calc
        g / m = (gap ω / m) * (w ω * g) := by
          calc
            g / m = (w ω * gap ω) * g / m := by rw [hwg, one_mul]
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hgap (mul_nonneg (hwB ω).1 hg)
    exact critical_parabolic_bracket_bound hUi hVi hψm hi hj hv₀ ho hψ₀ hψB hm hη (hwB ω).1 hψs hgz
  have hSliceAE : ∀ᵐ r ∂μ, ∀ᵐ ω ∂Q,
      (0 ≤ p r ω ∧ p r ω ≤ N r ω ∧ 0 ≤ y r ω) ∧
      (0 ≤ α r ω ∧ p r ω ^ 2 ≤ α r ω * (4 * y r ω + 2 * z * N r ω + 8 * ξ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc] with r hr
    exact hSlice r ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.1.le, hr.2⟩
  have hOrder : ∀ᵐ w ∂μ.prod Q, 0 ≤ p w.1 w.2 ∧ p w.1 w.2 ≤ N w.1 w.2 ∧ 0 ≤ y w.1 w.2 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const hpm).inter
      ((measurableSet_le hpm hNm).inter (measurableSet_le measurable_const hym)))).mpr
      (hSliceAE.mono fun _ hr => hr.mono fun _ hw => hw.1)
  have hBracket : ∀ᵐ w ∂μ.prod Q,
      0 ≤ α w.1 w.2 ∧ p w.1 w.2 ^ 2 ≤ α w.1 w.2 * (4 * y w.1 w.2 + 2 * z * N w.1 w.2 + 8 * ξ) :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const hαm).inter
      (measurableSet_le (hpm.pow_const 2) (hαm.mul
        (((hym.const_mul 4).add (hNm.const_mul (2 * z))).add_const (8 * ξ)))))).mpr
        (hSliceAE.mono fun _ hr => hr.mono fun _ hw => hw.2)
  have hLower (q : ℝ) (hq : q ∈ Icc 1 K) : ∀ᵐ r ∂μ,
      c / (1 + q) - Real.sqrt ξ * (Real.sqrt 2 * (q * Real.sqrt q)) ≤
        ∫ ω, p r ω * Real.exp (-(q * y r ω)) ∂Q := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc] with r hr
    have hr₁ : r ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.1.le, hr.2⟩
    have hr' : a + m * r - a ∈ Icc (m / 2) m := by
      rw [show a + m * r - a = m * r by ring]
      exact ⟨by simpa [mul_one_div] using mul_le_mul_of_nonneg_left hr.1.le hm.le,
        mul_le_of_le_one_right hm.le hr.2⟩
    have hU (ω : Ω) (t x : ℝ) (ht : t ∈ Ioc 0 (a + m * r)) : 0 ≤ U.field ω t x :=
      hPosU ω t x ⟨ht.1, ht.2.trans (hs₁ r hr₁).2⟩
    have hV (ω : Ω) (t x : ℝ) (ht : t ∈ Ioc 0 (a + m * r)) : 0 ≤ V.field ω t x :=
      hPosV ω t x ⟨ht.1, ht.2.trans (hs₁ r hr₁).2⟩
    have hO (t : ℝ) (ht : t ∈ Icc a (a + m * r)) : ∀ᵐ ω ∂P, ∀ x, V.field ω t x ≤ U.field ω t x :=
      hOrd t ⟨ht.1, ht.2.trans (hs₁ r hr₁).2⟩
    have hh := U.frozen_conditional_critical_late_lower hη ha hm hr' center hf hfI hBf
      V hInitU hInitV hSupU hSupV hU hV hO hE hEP hmass₀ (zero_lt_one.trans_le hq.1) hR
      hw (inv_nonneg.mpr hδ.le) (fun ω => (hwB ω).1) (fun ω => (hwB ω).2) hMass₀ hWG hY₀ hMom
      hφ.continuous hφI hφ₀ hφB hcore
    dsimp only at hh
    have hPair (ω : Ω) :
        (∫ x, J.indicator (fun _ => q / m) x * V.field ω (a + m * r) x) = q * y r ω := by
      rw [show q * y r ω = (q / m) * (∫ x in J, V.field ω (a + m * r) x) from by
        dsimp only [y]; ring, ← integral_const_mul,
        ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change J.indicator (fun _ => q / m) x * _ = J.indicator (fun x => (q / m) * V.field ω (a + m * r) x) x
        by_cases hx : x ∈ J <;> simp [hx]
    change c / (1 + q) - _ ≤ ∫ ω, Real.exp (-(∫ x, J.indicator (fun _ => q / m) x *
      V.field ω (a + m * r) x)) * p r ω ∂Q at hh
    simp_rw [hPair, mul_comm (Real.exp _)] at hh
    exact hh
  have hRatio' := (lintegral_mono' hμle le_rfl).trans hRatio
  have hB₀' : 0 ≤ B := by simpa only [B, Z, mul_one] using hB₀
  have hRatio'' : (∫⁻ r, ENNReal.ofReal (if 0 < p r.1 r.2 ∧ p r.1 r.2 < Real.exp K
      then α r.1 r.2 / p r.1 r.2 else 0) ∂μ.prod Q) ≤
        ENNReal.ofReal (2 * (4 + B + (C / 2) * (10 + B))) := by
    simpa only [B, Z, mul_one] using hRatio'
  have hL := critical_entropy_log_growth p N y α hpm hNm hym hK hC₀ hz hzK hξ hηK hB₀' hC
    hOrder hBracket (hAi.mono_measure hμle) hClip' hRatio'' hLower
  have hZ₀ : 0 ≤ᵐ[Q] Z := ((hSlice 1 ⟨zero_le_one, le_rfl⟩).mono fun _ h =>
    by simpa only [N, Z, mul_one] using h.1.1.trans h.1.2.1)
  have hZI : Integrable Z Q := by
    have hi := ((hSpatial 1 ⟨zero_le_one, le_rfl⟩).1.sub
      (hSpatial 1 ⟨zero_le_one, le_rfl⟩).2).integral_prod_left
    simpa only [Z, mul_one] using
      (integrable_cond_initial_event hEP hi).bdd_mul hwm.aestronglyMeasurable ⟨δ⁻¹, hwN⟩
  have hZm : Measurable Z := by
    have hm₁ : Measurable (N 1) :=
      hNm.comp (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => ((1 : ℝ), ω)))
    simpa only [N, Z, mul_one] using hm₁
  have hRwd := (critical_sizeBiased_clip_reward hZm hZI hZ₀ hK₀).2
  have hDen : 0 < 42 + 20 * C := by linarith [mul_nonneg (show (0 : ℝ) ≤ 20 by norm_num) hC]
  exact (sub_le_sub_right ((div_le_iff₀ hDen).mpr (by simpa only [B, mul_comm] using hL)) 1).trans hRwd

end SBM
