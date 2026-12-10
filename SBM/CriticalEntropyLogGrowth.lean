import SBM.CriticalEntropyAggregation

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
/-- The late weighted lower estimate and normalized bracket entropy
imply the logarithmic growth reward of the clipped terminal density. -/
theorem critical_entropy_log_growth
    (p A y α : ℝ → Ω → ℝ)
    (hp : Measurable (uncurry p)) (hA : Measurable (uncurry A)) (hy : Measurable (uncurry y))
    {K c z η B C : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hzK : z ≤ Real.exp (-(K / 2)) / K) (hη : 0 ≤ η)
    (hηK : η ≤ (K ^ 5)⁻¹) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hOrder : ∀ᵐ w ∂(volume.restrict (Ioc (1 / 2 : ℝ) 1)).prod P,
      0 ≤ p w.1 w.2 ∧ p w.1 w.2 ≤ A w.1 w.2 ∧ 0 ≤ y w.1 w.2)
    (hBracket : ∀ᵐ w ∂(volume.restrict (Ioc (1 / 2 : ℝ) 1)).prod P,
      0 ≤ α w.1 w.2 ∧
      p w.1 w.2 ^ 2 ≤ α w.1 w.2 * (4 * y w.1 w.2 + 2 * z * A w.1 w.2 + 8 * η))
    (hAInt : Integrable (uncurry A) ((volume.restrict (Ioc (1 / 2 : ℝ) 1)).prod P))
    (hClip : ∀ᵐ t ∂volume.restrict (Ioc (1 / 2 : ℝ) 1),
      (∫ ω, A t ω * min K (Real.log (max 1 (A t ω))) ∂P) ≤ B + 4)
    (hRatio : (∫⁻ w, ENNReal.ofReal
        (if 0 < p w.1 w.2 ∧ p w.1 w.2 < Real.exp K then α w.1 w.2 / p w.1 w.2 else 0)
        ∂(volume.restrict (Ioc (1 / 2 : ℝ) 1)).prod P) ≤
          ENNReal.ofReal (2 * (4 + B + (C / 2) * (10 + B))))
    (hLower : ∀ q ∈ Icc 1 K, ∀ᵐ t ∂volume.restrict (Ioc (1 / 2 : ℝ) 1),
        c / (1 + q) - Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q)) ≤
          ∫ ω, p t ω * Real.exp (-(q * y t ω)) ∂P) :
    c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C) ≤ (42 + 20 * C) * B := by
  let μ := volume.restrict (Ioc (1 / 2 : ℝ) 1)
  let Q := μ.prod P
  let ν := volume.restrict (Ioc (1 : ℝ) K)
  let R := 2 * (4 + B + (C / 2) * (10 + B))
  let I (q : ℝ) (w : ℝ × Ω) := p w.1 w.2 * Real.exp (-(q * y w.1 w.2))
  let ell (q : ℝ) := c / (1 + q) - Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q))
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hμ : μ.real univ = 1 / 2 := by norm_num [μ, measureReal_def, Real.volume_Ioc]
  have hηinv : η ≤ K⁻¹ := hηK.trans (inv_anti₀ (by linarith) (by
    calc
      K = K ^ 1 := (pow_one _).symm
      _ ≤ K ^ 5 := pow_le_pow_right₀ hK (by decide)))
  have hTotal := critical_entropy_laplace_aggregate μ (by rw [hμ]; norm_num) p A y α hp hA hy
    hK hz hzK hηinv hB (show 0 ≤ R by dsimp [R]; positivity) hOrder hBracket hAInt hClip hRatio
  have hIm : Measurable (fun w : ℝ × (ℝ × Ω) => I w.1 w.2) :=
    (hp.comp measurable_snd).mul (Real.continuous_exp.measurable.comp
      (measurable_fst.mul (hy.comp measurable_snd)).neg)
  have hIbounds (q : ℝ) (hq : q ∈ Ioc 1 K) : ∀ᵐ w ∂Q, ‖I q w‖ ≤ A w.1 w.2 := by
    filter_upwards [hOrder] with w hw
    change ‖p w.1 w.2 * Real.exp (-(q * y w.1 w.2))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hw.1 (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_right hw.1 (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hq.1.le) hw.2.2)))).trans hw.2.1
  have hIP (q : ℝ) (hq : q ∈ Ioc 1 K) : Integrable (I q) Q :=
    hAInt.mono' (hIm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hIbounds q hq)
  have hIdom : ∀ᵐ w ∂ν.prod Q, ‖I w.1 w.2‖ ≤ A w.2.1 w.2.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hIm.norm (hA.comp measurable_snd))).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 : ℝ) K) measurableSet_Ioc] with q hq
    exact hIbounds q hq
  have hA' : Integrable (fun w : ℝ × (ℝ × Ω) => A w.2.1 w.2.2) (ν.prod Q) :=
    (integrable_prod_iff (hA.comp measurable_snd).aestronglyMeasurable).2
      ⟨ae_of_all _ fun _ => hAInt, integrable_const (∫ w, ‖uncurry A w‖ ∂Q)⟩
  have hTwo : Integrable (fun w : ℝ × (ℝ × Ω) => I w.1 w.2) (ν.prod Q) :=
    hA'.mono' hIm.aestronglyMeasurable hIdom
  have hEll : IntervalIntegrable ell volume 1 K := by
    apply ContinuousOn.intervalIntegrable_of_Icc hK
    refine (continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun q hq => ?_)).sub ?_
    · have := hq.1
      change 1 + q ≠ 0
      linarith
    · fun_prop
  have hIntLower : (1 / 2 : ℝ) * (∫ q in (1 : ℝ)..K, ell q) ≤ ∫ q, ∫ w, I q w ∂Q ∂ν := by
    rw [intervalIntegral.integral_of_le hK, ← integral_const_mul]
    apply integral_mono_ae (hEll.1.const_mul _) hTwo.integral_prod_left
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (1 : ℝ) K) measurableSet_Ioc] with q hq
    rw [integral_prod (I q) (hIP q hq)]
    have hBound : (∫ _ : ℝ, ell q ∂μ) ≤ ∫ t, ∫ ω, I q (t, ω) ∂P ∂μ :=
      integral_mono_ae (integrable_const _) (hIP q hq).integral_prod_left (hLower q (Ioc_subset_Icc_self hq))
    simpa only [integral_const, hμ, smul_eq_mul] using hBound
  have hSwap : (∫ q, ∫ w, I q w ∂Q ∂ν) =
      ∫ w, p w.1 w.2 * (∫ q in (1 : ℝ)..K, Real.exp (-(q * y w.1 w.2))) ∂Q := by
    rw [integral_integral_swap hTwo]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp only [I, ν, intervalIntegral.integral_of_le hK, integral_const_mul]
  have hLog := critical_entropy_integral_log_lower hK hc hη hηK
  have hGain := (mul_le_mul_of_nonneg_left hLog (show (0 : ℝ) ≤ 1 / 2 by norm_num)).trans
    (hIntLower.trans_eq hSwap)
  change _ ≤ 20 * R + 2 * (B + 4) at hTotal
  dsimp only [R] at hTotal
  linarith only [hGain.trans hTotal]

end SBM
