import SBM.SignedBackwardHeatTest
import SBM.TestedFreeHeat

open MeasureTheory Set Filter Topology

namespace SBM

open private tested_heatFlow_symm from SBM.TestedFreeHeat

/-- Duality with the deterministic free heat flow contributes the
same signed time pairing as the stochastic convolution. -/
theorem SignedBackwardHeatTest.freeHeat_pairing_restart
    {g : ℝ → ℝ} {G D : ℝ × ℝ → ℝ} {T CG CD : ℝ}
    (h : SignedBackwardHeatTest G D T CG CD) (hCG : 0 ≤ CG) (hCD : 0 ≤ CD)
    (hg : Measurable g) (hgI : Integrable g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, G (t, x) * heatFlow g t x) - (∫ x, G (0, x) * g x) =
      ∫ s in 0..t, ∫ x, D (s, x) * heatFlow g s x := by
  let φ (s : ℝ) (x : ℝ) := D (clampTime T s, x)
  let ν := volume.restrict (Ioc 0 t)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hGM (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : |G (s, x)| ≤ CG :=
    (h.test_bound s hs x).trans (mul_le_of_le_one_right hCG
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))))
  have hφC : Continuous (fun p : ℝ × ℝ => φ p.1 p.2) :=
    continuous_timeClampedTest hT h.drift_continuous
  have hφB (s x : ℝ) : |φ s x| ≤ CD :=
    (h.drift_bound _ (clampTime_mem_Icc hT s) x).trans (mul_le_of_le_one_right hCD
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))))
  have hφEq (s : ℝ) (hs : s ∈ Icc 0 t) : φ s = fun x => D (s, x) := by
    funext x
    simp only [φ, clampTime_eq_self (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]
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
    refine ((integrable_const (1 : ℝ)).mul_prod (hgI.abs.const_mul CD)).mono'
      (hFm.mul (hg.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖heatFlow (φ z.1) z.1 z.2 * g z.2‖ ≤ 1 * (CD * |g z.2|)
    rw [one_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_heatFlow_le (hφC.comp (continuous_const.prodMk continuous_id)).measurable (hφB z.1) _ _)
      (abs_nonneg _)
  have hRestart (x : ℝ) :
      heatFlow (fun y => G (t, y)) t x - G (0, x) =
        ∫ s in 0..t, heatFlow (φ s) s x := by
    have he : (∫ s in 0..t, heatFlow (φ s) s x) =
        ∫ s in 0..t, heatFlow (fun y => D (s, y)) s x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun s hs => congrArg (fun f => heatFlow f s x) (hφEq s hs)
    rw [he]
    simpa only [sub_zero] using h.restart 0 h₀ t ht ht.1 x
  have hGMm (s : ℝ) (hs : s ∈ Icc 0 T) : Measurable (fun x => G (s, x)) :=
    (h.test_continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hs, mem_univ x⟩)).measurable
  rw [tested_heatFlow_symm hg hgI (hGMm t ht) (hGM t ht) t]
  have hA : Integrable (fun x => heatFlow (fun y => G (t, y)) t x * g x) := by
    refine (hgI.abs.const_mul CG).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (((measurable_heatFlow_pair (hGMm t ht)).comp
        (measurable_const.prodMk measurable_id)).mul hg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_heatFlow_le (hGMm t ht) (hGM t ht) t x) (abs_nonneg _)
  have hB : Integrable (fun x => G (0, x) * g x) :=
    (hgI.abs.const_mul CG).mono' ((hGMm 0 h₀).mul hg).aestronglyMeasurable (ae_of_all _ fun x => by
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
        ∫ x, D (s, x) * heatFlow g s x
      have hφm : Measurable (φ s) := (hφC.comp (continuous_const.prodMk continuous_id)).measurable
      rw [← tested_heatFlow_symm hg hgI hφm (hφB s) s, hφEq s hs]))

end SBM
