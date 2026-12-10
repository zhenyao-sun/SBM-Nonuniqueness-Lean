import SBM.CriticalEntropyLaplaceIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1400000 in
/-- The bracket entropy and the clipped tail jointly bound the full
weighted Laplace integral. The time measure may be restricted to the
late part of the unit slab. -/
theorem critical_entropy_laplace_aggregate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1)
    (p A y α : ℝ → Ω → ℝ)
    (hp : Measurable (uncurry p)) (hA : Measurable (uncurry A))
    (hy : Measurable (uncurry y))
    {K z η B R : ℝ} (hK : 1 ≤ K) (hz : 0 ≤ z)
    (hzK : z ≤ Real.exp (-(K / 2)) / K) (hη : η ≤ K⁻¹)
    (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hOrder : ∀ᵐ w ∂μ.prod P, 0 ≤ p w.1 w.2 ∧ p w.1 w.2 ≤ A w.1 w.2 ∧ 0 ≤ y w.1 w.2)
    (hBracket : ∀ᵐ w ∂μ.prod P, 0 ≤ α w.1 w.2 ∧
      p w.1 w.2 ^ 2 ≤ α w.1 w.2 * (4 * y w.1 w.2 + 2 * z * A w.1 w.2 + 8 * η))
    (hAInt : Integrable (uncurry A) (μ.prod P))
    (hClip : ∀ᵐ t ∂μ, (∫ ω, A t ω * min K (Real.log (max 1 (A t ω))) ∂P) ≤ B + 4)
    (hRatio : (∫⁻ w, ENNReal.ofReal
        (if 0 < p w.1 w.2 ∧ p w.1 w.2 < Real.exp K then α w.1 w.2 / p w.1 w.2 else 0)
        ∂μ.prod P) ≤ ENNReal.ofReal R) :
    (∫ w, p w.1 w.2 * (∫ q in (1 : ℝ)..K, Real.exp (-(q * y w.1 w.2))) ∂μ.prod P)
      ≤ 20 * R + 2 * (B + 4) := by
  let Q := μ.prod P
  let E := {w : ℝ × Ω | Real.exp (K / 2) < A w.1 w.2}
  let J (x : ℝ) := ∫ q in (1 : ℝ)..K, Real.exp (-(q * x))
  let I (w : ℝ × Ω) := p w.1 w.2 * J (y w.1 w.2)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hA
  have hJm : Measurable J := by
    let ν := volume.restrict (Ioc (1 : ℝ) K)
    have hm : Measurable (fun v : ℝ × ℝ => Real.exp (-(v.2 * v.1))) :=
      Real.continuous_exp.measurable.comp ((measurable_snd.mul measurable_fst).neg)
    simpa only [J, intervalIntegral.integral_of_le hK] using
      (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hJB (x : ℝ) (hx : 0 ≤ x) : J x ∈ Icc 0 K := by
    have hct : Continuous (fun q : ℝ => Real.exp (-(q * x))) := by fun_prop
    unfold J
    rw [intervalIntegral.integral_of_le hK]
    refine ⟨integral_nonneg (fun q => (Real.exp_pos _).le), ?_⟩
    have hV : (volume : Measure ℝ).real (Ioc (1 : ℝ) K) ≤ K := by
      rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hK)]
      linarith
    refine (le_trans ?_ hV)
    have he : (∫ _ : ℝ in Ioc (1 : ℝ) K, (1 : ℝ)) = volume.real (Ioc (1 : ℝ) K) := by simp
    rw [← he]
    refine integral_mono_ae (hct.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (by simp [Real.volume_Ioc])) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 : ℝ) K) measurableSet_Ioc] with q hq
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hq.1.le) hx))
  have hI₀ : 0 ≤ᵐ[Q] I :=
    hOrder.mono fun w hw => mul_nonneg hw.1 (hJB _ hw.2.2).1
  have hAI : ∀ᵐ w ∂Q, I w ≤ K * A w.1 w.2 :=
    hOrder.mono fun w hw => (mul_le_mul hw.2.1 (hJB _ hw.2.2).2
      (hJB _ hw.2.2).1 (hw.1.trans hw.2.1)).trans_eq (mul_comm _ _)
  have hIi : Integrable I Q :=
    (hAInt.const_mul K).mono' (hp.mul (hJm.comp hy)).aestronglyMeasurable
      (hI₀.mp (hAI.mono fun w hi h₀ => (Real.norm_of_nonneg h₀).trans_le hi))
  have hSmall : (∫ w, Eᶜ.indicator I w ∂Q) ≤ 20 * R := by
    have hNZ : 0 ≤ᵐ[Q] fun w => (1 / 20 : ℝ) * Eᶜ.indicator I w := by
      filter_upwards [hI₀] with w hw
      exact mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => hw) w)
    rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 1 / 20 by norm_num), ← integral_const_mul]
    have he : (20 * R) * (1 / 20 : ℝ) = R := by ring
    rw [mul_comm _ (20 * R), he]
    rw [← ENNReal.ofReal_le_ofReal_iff hR, ofReal_integral_eq_lintegral_ofReal ((hIi.indicator hEm.compl).const_mul _) hNZ]
    refine (lintegral_mono_ae ?_).trans hRatio
    filter_upwards [hOrder, hBracket] with w ho hb
    by_cases h : w ∈ E
    · rw [indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using h : w ∉ Eᶜ), mul_zero,
        ENNReal.ofReal_zero]
      exact zero_le _
    have hAcut : A w.1 w.2 ≤ Real.exp (K / 2) := le_of_not_gt h
    have hMass : z * A w.1 w.2 ≤ K⁻¹ := by
      calc
        _ ≤ z * Real.exp (K / 2) := mul_le_mul_of_nonneg_left hAcut hz
        _ ≤ (Real.exp (-(K / 2)) / K) * Real.exp (K / 2) :=
          mul_le_mul_of_nonneg_right hzK (Real.exp_pos _).le
        _ = _ := by rw [Real.exp_neg, div_mul_eq_mul_div, inv_mul_cancel₀ (Real.exp_pos _).ne', one_div]
    rw [indicator_of_mem (show w ∈ Eᶜ from h)]
    by_cases hp₀ : 0 < p w.1 w.2
    · obtain ⟨hBound, hcut⟩ := critical_entropy_bracket_lower_of_mass hK hp₀ ho.2.1 hAcut ho.2.2 hb.1
        hMass hη hb.2
      rw [if_pos ⟨hp₀, hcut⟩]
      exact ENNReal.ofReal_le_ofReal (by simpa only [I, J, ← mul_assoc] using hBound)
    · have he₀ := le_antisymm (le_of_not_gt hp₀) ho.1
      simp [I, he₀]
  have hTail : (∫ w, E.indicator I w ∂Q) ≤ 2 * (B + 4) := by
    rw [integral_prod _ (hIi.indicator hEm)]
    have hInt := (hIi.indicator hEm).integral_prod_left
    refine (integral_mono_ae hInt (integrable_const (2 * (B + 4))) ?_).trans ?_
    · have hm1 : MeasurableSet {w : ℝ × Ω | 0 ≤ A w.1 w.2 ∧ I w ≤ K * A w.1 w.2} :=
        (measurableSet_le measurable_const hA).inter (measurableSet_le (hp.mul (hJm.comp hy)) (hA.const_mul K))
      have hSlice := (Measure.ae_prod_iff_ae_ae hm1).mp
        ((hOrder.mono fun _ h => h.1.trans h.2.1).and hAI)
      filter_upwards [hSlice, hAInt.prod_right_ae, (hIi.indicator hEm).prod_right_ae, hClip] with t ht hi hI hB'
      let D := {ω | Real.exp (K / 2) < A t ω}
      have hmA : Measurable (A t) := hA.comp (measurable_const.prodMk measurable_id)
      have hmD : MeasurableSet D := measurableSet_lt measurable_const hmA
      have hEq (ω : Ω) : E.indicator I (t, ω) = D.indicator (I ∘ fun ω => (t, ω)) ω := by
        rfl
      have hDom : (∫ ω, E.indicator I (t, ω) ∂P) ≤ K * ∫ ω in D, A t ω ∂P := by
        rw [← integral_const_mul, ← integral_indicator hmD]
        apply integral_mono_ae hI ((hi.const_mul K).indicator hmD)
        filter_upwards [ht] with ω h
        rw [hEq]
        by_cases hw : ω ∈ D <;> simp [hw, h.2]
      have hTail' := largeMass_le_clippedLogMoment hK₀ hi hmA (ht.mono fun _ h => h.1)
      refine hDom.trans ((mul_le_mul_of_nonneg_left hTail' hK₀.le).trans ?_)
      rw [← mul_assoc, mul_div_cancel₀ _ hK₀.ne']
      exact mul_le_mul_of_nonneg_left hB' (by norm_num)
    · rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) hμ
  have hSplit : (∫ w, I w ∂Q) = (∫ w, E.indicator I w ∂Q) + (∫ w, Eᶜ.indicator I w ∂Q) := by
    rw [← integral_add (hIi.indicator hEm) (hIi.indicator hEm.compl)]
    exact integral_congr_ae (ae_of_all _ fun w => by
      by_cases hw : w ∈ E <;> simp [hw])
  change (∫ w, I w ∂Q) ≤ _
  rw [hSplit]
  linarith


/-- Integrating the uniform late weighted lower bound gives the
logarithmic reward, with bounded regularization loss. -/
theorem critical_entropy_integral_log_lower
    {K c η : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c) (hη : 0 ≤ η) (hηK : η ≤ (K ^ 5)⁻¹) :
    c / 2 * Real.log K - Real.sqrt 2 ≤
      ∫ q in (1 : ℝ)..K, c / (1 + q) - Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q)) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hInv (q : ℝ) (hq : q ∈ Icc (1 : ℝ) K) :
      c / 2 * q⁻¹ ≤ c / (1 + q) := by
    have hq₀ : 0 < q := zero_lt_one.trans_le hq.1
    rw [show c / 2 * q⁻¹ = c / (2 * q) by field_simp]
    exact div_le_div_of_nonneg_left hc (by positivity) (by linarith [hq.1])
  have hDen : ContinuousOn (fun q : ℝ => c / (1 + q)) (Icc (1 : ℝ) K) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun q hq => by
      have := hq.1
      linarith)
  have hInvI : IntervalIntegrable (fun q : ℝ => q⁻¹) volume 1 K :=
    ((continuousOn_id : ContinuousOn (fun q : ℝ => q) (Icc 1 K)).inv₀
      (fun q hq => (zero_lt_one.trans_le hq.1).ne')).intervalIntegrable_of_Icc hK
  have hExpI : IntervalIntegrable (fun q : ℝ => Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q))) volume 1 K :=
    (by fun_prop : Continuous (fun q : ℝ => Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q)))).intervalIntegrable ..
  have hDenI : IntervalIntegrable (fun q : ℝ => c / (1 + q)) volume 1 K := hDen.intervalIntegrable_of_Icc hK
  rw [intervalIntegral.integral_sub hDenI hExpI]
  have hLog : (∫ q in (1 : ℝ)..K, c / 2 * q⁻¹) = c / 2 * Real.log K := by
    rw [intervalIntegral.integral_const_mul, integral_inv]
    · simp
    · rw [uIcc_of_le hK]
      norm_num
  have hGain := intervalIntegral.integral_mono_on hK (hInvI.const_mul _) hDenI hInv
  rw [hLog] at hGain
  have hErr : (∫ q in (1 : ℝ)..K, Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q))) ≤ Real.sqrt 2 := by
    let D := Real.sqrt η * (Real.sqrt 2 * (K * Real.sqrt K))
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hBound : (∫ q in (1 : ℝ)..K, Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q))) ≤
        ∫ _ : ℝ in (1 : ℝ)..K, D := by
      apply intervalIntegral.integral_mono_on hK hExpI intervalIntegrable_const
      intro q hq
      have hq₀ : 0 ≤ q := zero_le_one.trans hq.1
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul hq.2 (Real.sqrt_le_sqrt hq.2)
          (Real.sqrt_nonneg _) hK₀.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hS : Real.sqrt η * K ^ 2 * Real.sqrt K ≤ 1 := by
      have hd : 0 < K ^ 5 := by positivity
      have hI : η * K ^ 5 ≤ 1 := by
        rw [inv_eq_one_div] at hηK
        exact (le_div_iff₀ hd).mp hηK
      apply (sq_le_sq₀ (by positivity) zero_le_one).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hη, Real.sq_sqrt hK₀.le]
      convert hI using 1 <;> ring
    refine hBound.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    calc
      (K - 1) * D ≤ K * D := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hD
      _ = (Real.sqrt η * K ^ 2 * Real.sqrt K) * Real.sqrt 2 := by unfold D; ring
      _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) hS
  linarith

end SBM
