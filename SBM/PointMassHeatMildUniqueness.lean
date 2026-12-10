import SBM.Duhamel
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped Topology Nat

namespace SBM

/-- Gaussian convolution preserves the envelope when estimating the
absolute spatial integrand in a heat Duhamel term. -/
theorem pointMassHeat_source_integrable {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {a s y : ℝ} {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioo a s))
    (h : ∀ r ∈ Ioo a s, ∀ z, |g (r, z)| ≤ b r * heatKernel (r - a) (z - y))
    (x : ℝ) :
    (∀ r ∈ Ioo a s, Integrable (fun z => heatKernel (s - r) (x - z) * g (r, z)) ∧
      (∫ z, |heatKernel (s - r) (x - z) * g (r, z)|) ≤
        b r * heatKernel (s - a) (x - y)) ∧
      IntegrableOn (fun r => heatFlow (fun z => g (r, z)) (s - r) x) (Ioo a s) ∧
      ∀ r ∈ Ioo a s, |heatFlow (fun z => g (r, z)) (s - r) x| ≤
        b r * heatKernel (s - a) (x - y) := by
  let p := heatKernel (s - a) (x - y)
  have hi (r : ℝ) (hr : r ∈ Ioo a s) :
      Integrable (fun z => heatKernel (s - r) (x - z) * g (r, z)) := by
    refine ((integrable_heatKernel_mul_heatKernel (sub_pos.mpr hr.2) (sub_pos.mpr hr.1)
      x y).const_mul (b r)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((continuous_heatKernel (sub_pos.mpr hr.2)).measurable.comp
          (measurable_const.sub measurable_id)).mul
        (hg.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
      simpa only [mul_left_comm (b r)] using
        mul_le_mul_of_nonneg_left (h r hr z) (heatKernel_nonneg _ _)
  have habs (r : ℝ) (hr : r ∈ Ioo a s) :
      (∫ z, |heatKernel (s - r) (x - z) * g (r, z)|) ≤ b r * p := by
    calc
      _ ≤ ∫ z, b r * (heatKernel (s - r) (x - z) * heatKernel (r - a) (z - y)) := by
        apply integral_mono (hi r hr).abs
          ((integrable_heatKernel_mul_heatKernel (sub_pos.mpr hr.2) (sub_pos.mpr hr.1)
            x y).const_mul (b r))
        intro z
        dsimp only
        rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_left_comm (b r)]
        exact mul_le_mul_of_nonneg_left (h r hr z) (heatKernel_nonneg _ _)
      _ = _ := by
        rw [integral_const_mul, integral_heatKernel_mul_heatKernel (sub_pos.mpr hr.2)
          (sub_pos.mpr hr.1), sub_add_sub_cancel]
  have hx (r : ℝ) (hr : r ∈ Ioo a s) :
      |heatFlow (fun z => g (r, z)) (s - r) x| ≤ b r * p := by
    rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
    exact abs_integral_le_integral_abs.trans (habs r hr)
  have hm : Measurable (fun r => heatFlow (fun z => g (r, z)) (s - r) x) := by
    have ht : Measurable (fun r : ℝ => s - r) := measurable_const.sub measurable_id
    have hpair : Measurable (fun p : ℝ × ℝ => heatKernel (s - p.1) (x - p.2)) := by
      unfold heatKernel
      apply Measurable.ite (measurableSet_lt measurable_const (ht.comp measurable_fst))
      · fun_prop
      · exact measurable_const
    unfold heatFlow
    exact Measurable.ite (measurableSet_lt measurable_const ht)
      (hpair.mul hg).stronglyMeasurable.integral_prod_right'.measurable
      (hg.comp (measurable_id.prodMk measurable_const))
  have hxi := (hb.mul_const p).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by simpa only [Real.norm_eq_abs] using hx r hr)
  exact ⟨fun r hr => ⟨hi r hr, habs r hr⟩, hxi, hx⟩

/-- A time-dependent coefficient multiplying a point-source Gaussian
envelope can be integrated in the linear heat Duhamel term. -/
theorem abs_heatDuhamel_le_pointMassEnvelope {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {a s y : ℝ} {b : ℝ → ℝ}
    (hb : IntegrableOn b (Ioo a s))
    (h : ∀ r ∈ Ioo a s, ∀ z, |g (r, z)| ≤ b r * heatKernel (r - a) (z - y))
    (x : ℝ) :
    |heatDuhamel g a s x| ≤ (∫ r in Ioo a s, b r) * heatKernel (s - a) (x - y) := by
  obtain ⟨_, hxi, hx⟩ := pointMassHeat_source_integrable hg hb h x
  rw [heatDuhamel, ← integral_mul_const]
  exact (abs_integral_le_integral_abs).trans <|
    integral_mono_ae hxi.abs (hb.mul_const _)
      ((ae_restrict_mem measurableSet_Ioo).mono hx)

private theorem integral_pointMassPower {a s : ℝ} (has : a < s) (n : ℕ) :
    (∫ r in Ioo a s, (r - a) ^ n) = (s - a) ^ (n + 1) / (n + 1 : ℕ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le has.le]
  calc
    _ = ∫ t in a - a..s - a, t ^ n :=
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ n) a
    _ = _ := by rw [integral_pow]; simp

/-- Uniqueness of the homogeneous linear heat Volterra equation with zero
initial mass in the point-source Gaussian envelope, for bounded killing on
the open slab. The envelope allows a singularity at the initial time. -/
theorem pointMassHeat_zero_of_homogeneous_mild {A w : ℝ × ℝ → ℝ}
    (hA : Measurable A) (hw : Measurable w)
    {a T y B C : ℝ} (hB : 0 ≤ B)
    (hAb : ∀ r ∈ Ioo a T, ∀ z, |A (r, z)| ≤ B)
    (hwc : ∀ r ∈ Ioc a T, ∀ z, |w (r, z)| ≤ C * heatKernel (r - a) (z - y))
    (hEq : ∀ r ∈ Ioc a T, ∀ z,
      w (r, z) = heatDuhamel (fun p => A p * w p) a r z) :
    ∀ s ∈ Ioc a T, ∀ x, w (s, x) = 0 := by
  have hstep (n : ℕ) : ∀ s ∈ Ioc a T, ∀ x,
      |w (s, x)| ≤ (C * B ^ n * (s - a) ^ n / (n ! : ℝ)) * heatKernel (s - a) (x - y) := by
    induction n with
    | zero => simpa using hwc
    | succ n ih =>
      intro s hs x
      let K := C * B ^ (n + 1) / (n ! : ℝ)
      let b (r : ℝ) := K * (r - a) ^ n
      have hb : IntegrableOn b (Ioo a s) := by
        have hc : Continuous b := by dsimp [b]; fun_prop
        exact (hc.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hbound (r : ℝ) (hr : r ∈ Ioo a s) (z : ℝ) :
          |A (r, z) * w (r, z)| ≤ b r * heatKernel (r - a) (z - y) := by
        rw [abs_mul]
        calc
          _ ≤ B * ((C * B ^ n * (r - a) ^ n / (n ! : ℝ)) * heatKernel (r - a) (z - y)) :=
            mul_le_mul (hAb r ⟨hr.1, hr.2.trans_le hs.2⟩ z)
              (ih r ⟨hr.1, hr.2.le.trans hs.2⟩ z) (abs_nonneg _) hB
          _ = _ := by dsimp [b, K]; rw [pow_succ B]; ring
      rw [hEq s hs, Nat.factorial_succ]
      convert abs_heatDuhamel_le_pointMassEnvelope (hA.mul hw) hb hbound x using 2
      simp only [b, integral_const_mul, integral_pointMassPower hs.1 n, Nat.cast_mul]
      dsimp [K]
      ring
  intro s hs x
  have ht : Tendsto (fun n : ℕ => (C * heatKernel (s - a) (x - y)) *
      (B * (s - a)) ^ n / (n ! : ℝ)) atTop (𝓝 0) := by
    convert (Real.summable_pow_div_factorial (B * (s - a))).mul_left
      (C * heatKernel (s - a) (x - y)) |>.tendsto_atTop_zero using 1
    funext n
    ring
  have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => by
    convert hstep n s hs x using 1
    rw [mul_pow]
    ring)
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

end SBM
