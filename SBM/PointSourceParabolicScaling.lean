import SBM.OrnsteinUhlenbeckGaussian
import SBM.PointSourceStrengthProfile

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- Spatial dilation by a positive factor (a) runs the free heat flow at
(a^2) times the original time. -/
theorem heatFlow_parabolic_scale (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (t x : ℝ) :
    heatFlow (fun z => f (a * z)) t x = heatFlow f (a ^ 2 * t) (a * x) := by
  by_cases ht : 0 < t
  · have ht' : 0 < a ^ 2 * t := by positivity
    rw [heatFlow, if_pos ht, heatFlow, if_pos ht']
    calc
      _ = ∫ y, a * (heatKernel (a ^ 2 * t) (a * x - a * y) * f (a * y)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          dsimp only
          rw [heatKernel_sq_scale ha ht, mul_comm t (a ^ 2), mul_sub, mul_assoc]
      _ = _ := by
        let g : ℝ → ℝ := fun z => heatKernel (a ^ 2 * t) (a * x - z) * f z
        change (∫ y, a * g (a * y)) = ∫ y, g y
        rw [integral_const_mul, Measure.integral_comp_mul_left g, abs_of_pos (inv_pos.mpr ha),
          smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  · have ht' : ¬ 0 < a ^ 2 * t := not_lt.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (le_of_not_gt ht))
    simp [heatFlow, ht, ht']

/-- The same change of variables in the Duhamel term, including its time
Jacobian. -/
theorem heatDuhamel_parabolic_scale (g : ℝ × ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatDuhamel (fun p => g (a ^ 2 * p.1, a * p.2)) 0 t x =
      (a ^ 2)⁻¹ * heatDuhamel g 0 (a ^ 2 * t) (a * x) := by
  have ht' : 0 ≤ a ^ 2 * t := by positivity
  simp only [heatDuhamel_eq_intervalIntegral _ ht, heatDuhamel_eq_intervalIntegral _ ht']
  let f : ℝ → ℝ := fun r => heatFlow (fun z => g (r, z)) (a ^ 2 * t - r) (a * x)
  calc
    _ = ∫ r in 0..t, f (a ^ 2 * r) := by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only [f]
      rw [heatFlow_parabolic_scale (fun z => g (a ^ 2 * r, z)) ha, mul_sub]
    _ = _ := by
      rw [intervalIntegral.integral_comp_mul_left f (pow_ne_zero 2 ha.ne'), mul_zero, smul_eq_mul]

/-- Gaussian regularization is preserved by the parabolic dilation. The
strength scales by (a) and the mollifying variance by (a^{-2}). -/
theorem IsRegularizedPointSource.parabolic_scale {q e a : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q e 0 u) (he : 0 < e) (ha : 0 < a) :
    IsRegularizedPointSource (q * a) (e / a ^ 2) 0
      (fun p => a ^ 2 * u (a ^ 2 * p.1, a * p.2)) := by
  let w : ℝ × ℝ → ℝ := fun p => a ^ 2 * u (a ^ 2 * p.1, a * p.2)
  have hm : Measurable (fun p : ℝ × ℝ => (a ^ 2 * p.1, a * p.2)) :=
    (measurable_fst.const_mul _).prodMk (measurable_snd.const_mul _)
  have he' : 0 < e / a ^ 2 := by positivity
  have hscale {v : ℝ} (hv : 0 < v) (x : ℝ) :
      (q * a) * heatKernel (v / a ^ 2) x = a ^ 2 * (q * heatKernel v (a * x)) := by
    rw [heatKernel_sq_scale ha (show 0 < v / a ^ 2 by positivity),
      div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    ring
  refine ⟨(hu.1.comp hm).const_mul _, ?_⟩
  intro t ht x
  have ht' : 0 ≤ a ^ 2 * t := by positivity
  obtain ⟨h₀, h₁, hEq⟩ := hu.2 (a ^ 2 * t) ht' (a * x)
  simp only [sub_zero] at h₁ hEq ⊢
  refine ⟨mul_nonneg (sq_nonneg a) h₀, ?_, ?_⟩
  · have heq : (a ^ 2 * t + e) / a ^ 2 = t + e / a ^ 2 := by
      rw [add_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne')]
    rw [← heq, hscale (show 0 < a ^ 2 * t + e by positivity)]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)
  · let f : ℝ → ℝ := fun z => q * heatKernel e z
    let g : ℝ × ℝ → ℝ := fun p => u p ^ 2
    have hin : (fun z => q * a * heatKernel (e / a ^ 2) z) =
        fun z => a ^ 2 * f (a * z) := funext fun z => hscale he z
    have hsq : (fun p : ℝ × ℝ => (a ^ 2 * u (a ^ 2 * p.1, a * p.2)) ^ 2) =
        fun p => (a ^ 2) ^ 2 * g (a ^ 2 * p.1, a * p.2) := by
      funext p
      dsimp only [g]
      ring
    rw [hEq]
    simp only [quadraticAbsorptionMap, sub_zero]
    rw [hin, hsq, heatFlow_const_mul (fun z => f (a * z)) (a ^ 2),
      heatFlow_parabolic_scale f ha,
      heatDuhamel_const_mul (fun p => g (a ^ 2 * p.1, a * p.2)) ((a ^ 2) ^ 2),
      heatDuhamel_parabolic_scale g ha ht]
    field_simp [ha.ne']
    ring

/-- The exact point-source scaling identity in the archived spectral
argument, obtained by scaling the regularizations and passing to the limit. -/
theorem IsPointSourceLimit.parabolic_scale {q a : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q 0 u) (hv : IsPointSourceLimit (q * a) 0 v)
    (hq : 0 ≤ q) (ha : 0 < a) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    a ^ 2 * u (a ^ 2 * t, a * x) = v (t, x) := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU using fun n : ℕ => exists_isRegularizedPointSource hq (he n) 0
  let W : ℕ → ℝ × ℝ → ℝ := fun n p => a ^ 2 * U n (a ^ 2 * p.1, a * p.2)
  have hW (n : ℕ) : IsRegularizedPointSource (q * a) (e n / a ^ 2) 0 (W n) :=
    (hU n).parabolic_scale (he n) ha
  have he' (n : ℕ) : 0 < e n / a ^ 2 := div_pos (he n) (sq_pos_of_pos ha)
  have he₀' : Tendsto (fun n => e n / a ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using he₀.div_const (a ^ 2)
  exact tendsto_nhds_unique
    ((hu.tendsto_of_sequence he he₀ hU (show 0 < a ^ 2 * t by positivity) (a * x)).const_mul (a ^ 2))
    (hv.tendsto_of_sequence he' he₀' hW ht x)

end SBM
