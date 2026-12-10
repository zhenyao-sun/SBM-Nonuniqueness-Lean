import SBM.TemperedBackwardAbsorption
import SBM.TestedFreeHeat

open MeasureTheory Set Filter Topology

namespace SBM

open private tested_heatFlow_symm from SBM.TestedFreeHeat

/-- Duality with the deterministic free heat flow contributes the
same quadratic time pairing as the stochastic convolution. -/
theorem BackwardAbsorptionLogLaplaceTest.freeHeat_pairing_restart
    {f g : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M : ℝ}
    (h : BackwardAbsorptionLogLaplaceTest f G T M)
    (hg : Measurable g) (hgI : Integrable g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, G (t, x) * heatFlow g t x) - (∫ x, G (0, x) * g x) =
      ∫ s in 0..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * heatFlow g s x := by
  let φ (s : ℝ) (x : ℝ) := backwardQuadraticTest G T s.toNNReal x
  let ν := volume.restrict (Ioc 0 t)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hGM (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : |G (s, x)| ≤ M := by
    have he := h.nonneg_bounded (s, x) ⟨hs, mem_univ _⟩
    exact (abs_of_nonneg he.1).trans_le he.2
  have hM : 0 ≤ M := (abs_nonneg _).trans (hGM t ht 0)
  have hC : Continuous (fun p : ℝ × ℝ => G (clampTime T p.1, p.2)) :=
    h.spatial.value_continuous.comp_continuous (((continuous_clampTime T).comp continuous_fst).prodMk
      continuous_snd) (fun p => ⟨clampTime_mem_Icc hT p.1, mem_univ _⟩)
  have hφC : Continuous (fun p : ℝ × ℝ => φ p.1 p.2) :=
    (continuous_const (y := (1 / 2 : ℝ))).mul
      ((hC.comp ((continuous_subtype_val.comp (continuous_real_toNNReal.comp continuous_fst)).prodMk
        continuous_snd)).pow 2)
  have hφB (s x : ℝ) : |φ s x| ≤ M ^ 2 / 2 := by
    have ht := hGM (clampTime T s.toNNReal) (clampTime_mem_Icc hT _) x
    have hr := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hr
    change |(1 / 2 : ℝ) * G (clampTime T s.toNNReal, x) ^ 2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hφEq (s : ℝ) (hs : s ∈ Icc 0 t) : φ s = fun x => (1 / 2 : ℝ) * G (s, x) ^ 2 := by
    funext x
    simp only [φ, backwardQuadraticTest, Real.coe_toNNReal _ hs.1,
      clampTime_eq_self (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]
  have hFm : Measurable (fun p : ℝ × ℝ => heatFlow (φ p.1) p.1 p.2) := by
    have hsplit : (fun p : ℝ × ℝ => heatFlow (φ p.1) p.1 p.2) =
        fun p => if 0 < p.1 then ∫ y, heatKernel p.1 (p.2 - y) * φ p.1 y else φ p.1 p.2 := rfl
    rw [hsplit]
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ hφC.measurable
    have hfun : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        heatKernel p.1.1 (p.1.2 - p.2) * φ p.1.1 p.2) :=
      (measurable_heatKernel_parameters.comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))).mul
        (hφC.measurable.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hfun.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  let F (z : ℝ × ℝ) := heatFlow (φ z.1) z.1 z.2 * g z.2
  have hF : Integrable F (ν.prod volume) := by
    letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
    refine ((integrable_const (1 : ℝ)).mul_prod (hgI.abs.const_mul (M ^ 2 / 2))).mono'
      (hFm.mul (hg.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖heatFlow (φ z.1) z.1 z.2 * g z.2‖ ≤ 1 * ((M ^ 2 / 2) * |g z.2|)
    rw [one_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_heatFlow_le (hφC.comp (continuous_const.prodMk continuous_id)).measurable (hφB z.1) _ _)
      (abs_nonneg _)
  have hRestart (x : ℝ) :
      heatFlow (fun y => G (t, y)) t x - G (0, x) =
        ∫ s in 0..t, heatFlow (φ s) s x := by
    have hs := h.restart 0 h₀ t ht ht.1 x
    simp only [sub_zero] at hs
    have he : (∫ s in 0..t, heatFlow (φ s) s x) =
        (1 / 2 : ℝ) * ∫ s in 0..t, heatFlow (fun y => G (s, y) ^ 2) s x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro s hs
      change heatFlow (φ s) s x = (1 / 2 : ℝ) * heatFlow (fun y => G (s, y) ^ 2) s x
      rw [hφEq s hs, heatFlow_const_mul]
    rw [he]
    linarith
  have hGMm (s : ℝ) (hs : s ∈ Icc 0 T) : Measurable (fun x => G (s, x)) :=
    (h.spatial.slices s hs).continuous.measurable
  rw [tested_heatFlow_symm hg hgI (hGMm t ht) (hGM t ht) t]
  have hA : Integrable (fun x => heatFlow (fun y => G (t, y)) t x * g x) := by
    refine (hgI.abs.const_mul M).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (((measurable_heatFlow_pair (hGMm t ht)).comp
        (measurable_const.prodMk measurable_id)).mul hg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_heatFlow_le (hGMm t ht) (hGM t ht) t x) (abs_nonneg _)
  have hB : Integrable (fun x => G (0, x) * g x) :=
    (hgI.abs.const_mul M).mono' ((hGMm 0 h₀).mul hg).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hGM 0 h₀ x) (abs_nonneg _))
  rw [← integral_sub hA hB]
  have hSwap : (∫ x, (∫ s in 0..t, heatFlow (φ s) s x) * g x) =
      ∫ s in 0..t, ∫ x, heatFlow (φ s) s x * g x := by
    simp_rw [intervalIntegral.integral_of_le ht.1, ← integral_mul_const]
    exact (integral_integral_swap (f := fun s x => heatFlow (φ s) s x * g x) hF).symm
  calc
    _ = ∫ x, (∫ s in 0..t, heatFlow (φ s) s x) * g x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change heatFlow (fun y => G (t, y)) t x * g x - G (0, x) * g x =
          (∫ s in 0..t, heatFlow (φ s) s x) * g x
        rw [← sub_mul, hRestart]
    _ = _ := hSwap.trans (intervalIntegral.integral_congr (by
      rw [uIcc_of_le ht.1]
      intro s hs
      change (∫ x, heatFlow (φ s) s x * g x) =
        ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * heatFlow g s x
      have hφm : Measurable (φ s) := (hφC.comp (continuous_const.prodMk continuous_id)).measurable
      rw [← tested_heatFlow_symm hg hgI hφm (hφB s) s, hφEq s hs]))

end SBM
