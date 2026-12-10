import SBM.RegularizedFrozenBackwardTest
import SBM.TemperedBackwardAbsorption
import SBM.WhiteNoiseSpatialWeight

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

/-- Subtracting two backward absorption restart equations gives the
exact Walsh kernel on any positive-time slab, including its left endpoint. -/
theorem BackwardAbsorptionLogLaplaceTest.testedHeatKernel_restart_on
    {ρ : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {H M a t : ℝ}
    (h : BackwardAbsorptionLogLaplaceTest ρ G H M)
    (ha : 0 < a) (hat : a ≤ t) (htH : t ≤ H) (z : SpaceTime) :
    testedHeatKernel (fun x => G (t, x)) t z - testedHeatKernel (fun x => G (a, x)) a z -
      (if a ≤ z.1 ∧ z.1 < t then G z else 0) =
      ∫ s in a..t, testedHeatKernel (backwardQuadraticTest G H s.toNNReal) s.toNNReal z := by
  have hT : 0 ≤ H := ha.le.trans (hat.trans htH)
  have ha' : a ∈ Icc 0 H := ⟨ha.le, hat.trans htH⟩
  have ht' : t ∈ Icc 0 H := ⟨ha.le.trans hat, htH⟩
  have haEq := h.testedHeatKernel_restart ha' z
  have htEq := h.testedHeatKernel_restart ht' z
  let Q := backwardQuadraticTest G H
  have hCt : Continuous (fun p : ℝ × ℝ => G (clampTime H p.1, p.2)) :=
    h.spatial.value_continuous.comp_continuous (((continuous_clampTime H).comp continuous_fst).prodMk
      continuous_snd) (fun p => ⟨clampTime_mem_Icc hT p.1, mem_univ _⟩)
  have hQ : Continuous (fun p : ℝ≥0 × ℝ => Q p.1 p.2) :=
    (continuous_const (y := (1 / 2 : ℝ))).mul
      ((hCt.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).pow 2)
  let R (s : ℝ) := testedHeatKernel (Q s.toNNReal) s.toNNReal z
  have hRm : Measurable R := (measurable_movingTestedHeatKernel hQ.measurable).comp
    (continuous_real_toNNReal.measurable.prodMk measurable_const)
  have hRB (s : ℝ) : |R s| ≤ (1 / 2 : ℝ) * M ^ 2 := by
    have hB (x : ℝ) : |Q s.toNNReal x| ≤ (1 / 2 : ℝ) * M ^ 2 := by
      have hx := h.nonneg_bounded (clampTime H (s.toNNReal : ℝ), x)
        ⟨clampTime_mem_Icc hT _, mem_univ _⟩
      rw [show Q s.toNNReal x = (1 / 2 : ℝ) * G (clampTime H (s.toNNReal : ℝ), x) ^ 2 from rfl,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) (by norm_num)
    unfold R testedHeatKernel
    split
    · exact abs_heatFlow_le (hQ.comp (continuous_const.prodMk continuous_id)).measurable hB _ _
    · simp
      positivity
  have hInt (x y : ℝ) (hxy : x ≤ y) : IntervalIntegrable R volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact (integrableOn_const (C := (1 / 2 : ℝ) * M ^ 2) (by simp [Real.volume_Ioc])).mono'
      hRm.aestronglyMeasurable (ae_of_all _ fun s => (Real.norm_eq_abs _).trans_le (hRB s))
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (hInt 0 a ha.le) (hInt a t hat)
  have hCut :
      (if 0 < z.1 ∧ z.1 < t then G z else 0) -
        (if 0 < z.1 ∧ z.1 < a then G z else 0) =
        (if a ≤ z.1 ∧ z.1 < t then G z else 0) := by
    by_cases hza : z.1 < a
    · have hzt := hza.trans_le hat
      by_cases hz₀ : 0 < z.1 <;> simp [hza.not_ge, hza, hzt, hz₀]
    · have haz := le_of_not_gt hza
      simp [hza, haz, ha.trans_le haz]
  change _ = ∫ s in a..t, R s
  change _ = ∫ s in 0..a, R s at haEq
  change _ = ∫ s in 0..t, R s at htEq
  rw [← hCut]
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1400000 in
/-- The actual nonnegative backward absorption test on a frozen
regularized field has its absorption pairing as drift. Its regularized
Walsh bracket is tracked separately. -/
theorem PrescribedRegularizedMildOn.exists_frozen_absorption_test
    {η a t T H M : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t)
    (htH : t ≤ H) (htT : t ≤ T)
    {f ρ : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreeze : ∀ ω r x, a < r → b ω r x = 0)
    {G : ℝ × ℝ → ℝ} (h : BackwardAbsorptionLogLaplaceTest ρ G H M)
    {D : ℝ → ℝ} (hD : Integrable D) (hGD : ∀ s ∈ Icc 0 H, ∀ x, G (s, x) ≤ D x) :
    ∃ k : PredictableL2 F,
      (k.val = fun z => (if a ≤ z.2.1 ∧ z.2.1 < t then G z.2 else 0) *
        regularizedCoeff η (u z.1 z.2.1 z.2.2)) ∧
      ∀ᵐ ω ∂P, (∫ x, G (t, x) * u ω t x) - (∫ x, G (a, x) * u ω a x) =
        W.walshIntegral.integral k ω + ∫ s in a..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * u ω s x := by
  have hH : 0 ≤ H := ha.le.trans (hat.trans htH)
  have ha' : a ∈ Icc 0 H := ⟨ha.le, hat.trans htH⟩
  have ht' : t ∈ Icc 0 H := ⟨ha.le.trans hat, htH⟩
  have hCt : Continuous (fun p : ℝ × ℝ => G (clampTime H p.1, p.2)) :=
    h.spatial.value_continuous.comp_continuous (((continuous_clampTime H).comp continuous_fst).prodMk
      continuous_snd) (fun p => ⟨clampTime_mem_Icc hH p.1, mem_univ _⟩)
  have hGc (s : ℝ) (hs : s ∈ Icc 0 H) : Continuous (fun x => G (s, x)) :=
    (h.spatial.slices s hs).continuous
  have hG₀ (s : ℝ) (hs : s ∈ Icc 0 H) (x : ℝ) : 0 ≤ G (s, x) :=
    (h.nonneg_bounded (s, x) ⟨hs, mem_univ _⟩).1
  have hGB (s : ℝ) (hs : s ∈ Icc 0 H) (x : ℝ) : |G (s, x)| ≤ M :=
    (abs_of_nonneg (hG₀ s hs x)).trans_le (h.nonneg_bounded (s, x) ⟨hs, mem_univ _⟩).2
  have hGI (s : ℝ) (hs : s ∈ Icc 0 H) : Integrable (fun x => G (s, x)) :=
    hD.mono' (hGc s hs).aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (hG₀ s hs x)).trans_le (hGD s hs x))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hGB t ht' 0)
  let Q := backwardQuadraticTest G H
  have hQ : Continuous (fun p : ℝ≥0 × ℝ => Q p.1 p.2) :=
    (continuous_const (y := (1 / 2 : ℝ))).mul
      ((hCt.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).pow 2)
  have hQEq (s : ℝ) (hs : s ∈ Icc a t) (x : ℝ) :
      Q s.toNNReal x = (1 / 2 : ℝ) * G (s, x) ^ 2 := by
    simp only [Q, backwardQuadraticTest, Real.coe_toNNReal s (ha.le.trans hs.1),
      clampTime_eq_self (show s ∈ Icc 0 H from ⟨ha.le.trans hs.1, hs.2.trans htH⟩)]
  have hQD (s : ℝ≥0) (x : ℝ) : |Q s x| ≤ (M / 2) * D x := by
    let r := clampTime H s
    have hr := clampTime_mem_Icc hH (s : ℝ)
    have hc := mul_le_mul ((le_abs_self _).trans (hGB r hr x)) (hGD r hr x) (hG₀ r hr x) hM
    change |(1 / 2 : ℝ) * G (r, x) ^ 2| ≤ _
    rw [abs_of_nonneg (by positivity), pow_two]
    linarith
  have hQB (s : ℝ≥0) (x : ℝ) : |Q s x| ≤ M ^ 2 / 2 := by
    let r := clampTime H s
    have hr := clampTime_mem_Icc hH (s : ℝ)
    change |(1 / 2 : ℝ) * G (r, x) ^ 2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    linarith [pow_le_pow_left₀ (hG₀ r hr x) ((le_abs_self _).trans (hGB r hr x)) 2]
  let J (z : SpaceTime) := if a ≤ z.1 ∧ z.1 < t then G z else 0
  have hJ : Measurable J := by
    have he : J = fun z => if a ≤ z.1 ∧ z.1 < t then G (clampTime H z.1, z.2) else 0 := by
      funext z
      by_cases hz : a ≤ z.1 ∧ z.1 < t
      · simp [J, hz, clampTime_eq_self (show z.1 ∈ Icc 0 H from
          ⟨ha.le.trans hz.1, hz.2.le.trans htH⟩)]
      · simp [J, hz]
    rw [he]
    exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)) hCt.measurable measurable_const
  have hJ₀ (p : SpaceTime) (hp : p.1 ≤ 0) : J p = 0 := by
    simp [J, show ¬ a ≤ p.1 from fun H => ha.not_ge (H.trans hp)]
  have hJt (p : SpaceTime) (hp : J p ≠ 0) : p.1 ≤ T := by
    by_contra H
    exact hp (by simp [J, show ¬p.1 < t from fun hpt => H (hpt.le.trans htT)])
  have hJi : Integrable (fun p => J p ^ 2) intensity := by
    let E := Ico a t
    have hE : Integrable ((E.indicator (fun _ => (1 : ℝ)))) volume :=
      (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp [Real.volume_Ico]))
    refine ((hE.mul_prod (hD.const_mul M)).mono_measure Measure.restrict_le_self).mono'
      (hJ.pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hz : z.1 ∈ E
      · have hr : z.1 ∈ Icc 0 H := ⟨ha.le.trans hz.1, hz.2.le.trans htH⟩
        simp only [J, if_pos (show a ≤ z.1 ∧ z.1 < t from hz), indicator_of_mem hz, one_mul, pow_two]
        exact mul_le_mul ((le_abs_self _).trans (hGB z.1 hr z.2)) (hGD z.1 hr z.2) (hG₀ z.1 hr z.2) hM
      · have hz' : ¬(a ≤ z.1 ∧ z.1 < t) := hz
        simp [J, hz, hz']
  have hRestart (x : ℝ) :
      heatFlow (fun y => G (t, y)) (t - a) x - G (a, x) =
        ∫ s in a..t, heatFlow (Q s.toNNReal) (s - a) x := by
    have he : (∫ s in a..t, heatFlow (Q s.toNNReal) (s - a) x) =
        (1 / 2 : ℝ) * ∫ s in a..t, heatFlow (fun y => G (s, y) ^ 2) (s - a) x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hat]
      intro s hs
      change heatFlow (Q s.toNNReal) (s - a) x = (1 / 2 : ℝ) * heatFlow (fun y => G (s, y) ^ 2) (s - a) x
      rw [show Q s.toNNReal = (fun y => (1 / 2 : ℝ) * G (s, y) ^ 2) from funext (hQEq s hs),
        heatFlow_const_mul]
    rw [he]
    linarith [h.restart a ha' t ht' hat x]
  obtain ⟨k, hk, he⟩ := U.exists_frozen_backward_test hη ha hat htT hf hfI hb hbI hFreeze
    (hGc a ha') (hGc t ht') (hGI a ha') (hGI t ht') (hGB a ha') (hGB t ht')
    Q hQ (hD.const_mul (M / 2)) hQD hQB J hJ hJ₀ hJt hJi
    (h.testedHeatKernel_restart_on ha hat htH) hRestart
  refine ⟨k, hk, ?_⟩
  have hTime (ω : Ω) : (∫ s in a..t, ∫ x, Q s.toNNReal x * u ω s x) =
      ∫ s in a..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * u ω s x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hat]
    exact fun s hs => by simp_rw [hQEq s hs]
  exact he.mono (fun ω hω => by simpa only [hTime ω] using hω)

end SBM
