import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped Nat

namespace SBM

private theorem integral_Ioo_split {f : ℝ → ℝ} {a r s : ℝ}
    (har : a ≤ r) (hrs : r ≤ s) (hf : IntegrableOn f (Ioo a s)) :
    (∫ t in Ioo a r, f t) + (∫ t in Ioo r s, f t) = ∫ t in Ioo a s, f t := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le har).mpr
    (hf.mono_set (Ioo_subset_Ioo_right hrs))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hrs).mpr
    (hf.mono_set (Ioo_subset_Ioo_left har))
  simpa only [intervalIntegral.integral_of_le har, intervalIntegral.integral_of_le hrs,
    intervalIntegral.integral_of_le (har.trans hrs), integral_Ioc_eq_integral_Ioo] using
    intervalIntegral.integral_add_adjacent_intervals h₁ h₂

private theorem integral_ordered_pair_swap {f g : ℝ → ℝ} (hmf : Measurable f) (hmg : Measurable g)
    {a s : ℝ} (hf : IntegrableOn f (Ioo a s)) (hg : IntegrableOn g (Ioo a s)) :
    (∫ r in Ioo a s, f r * ∫ v in Ioo r s, g v) =
      ∫ v in Ioo a s, g v * ∫ r in Ioo a v, f r := by
  let ν := volume.restrict (Ioo a s)
  let H (p : ℝ × ℝ) := if p.1 < p.2 then f p.1 * g p.2 else 0
  have hh : Measurable H := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    ((hmf.comp measurable_fst).mul (hmg.comp measurable_snd)) measurable_const
  have hi : Integrable H (ν.prod ν) :=
    (hf.abs.mul_prod hg.abs).mono' hh.aestronglyMeasurable (ae_of_all _ fun p => by
      simp only [H, Real.norm_eq_abs]
      split
      · exact (abs_mul _ _).le
      · simp only [abs_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h₁ (r : ℝ) (hr : r ∈ Ioo a s) :
      (∫ v, H (r, v) ∂ν) = f r * ∫ v in Ioo r s, g v := by
    have he : (fun v => H (r, v)) =ᵐ[ν] (Ioo r s).indicator (fun v => f r * g v) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun v hv => by
        simp only [H, indicator, mem_Ioo, hv.2, and_true]
    rw [integral_congr_ae he, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hr.1.le), integral_const_mul]
  have h₂ (v : ℝ) (hv : v ∈ Ioo a s) :
      (∫ r, H (r, v) ∂ν) = g v * ∫ r in Ioo a v, f r := by
    have he : (fun r => H (r, v)) =ᵐ[ν] (Ioo a v).indicator (fun r => f r * g v) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        simp only [H, indicator, mem_Ioo, hr.1, true_and]
    rw [integral_congr_ae he, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hv.2.le), integral_mul_const, mul_comm]
  calc
    _ = ∫ r, (∫ v, H (r, v) ∂ν) ∂ν := (setIntegral_congr_fun measurableSet_Ioo h₁).symm
    _ = ∫ v, (∫ r, H (r, v) ∂ν) ∂ν := integral_integral_swap hi
    _ = _ := setIntegral_congr_fun measurableSet_Ioo h₂

/-- Ordered time integrals of a signed integrable path coefficient have
the factorial normalization, also when the coefficient has an integrable
singularity at the initial time. -/
theorem integral_mul_primitive_pow {f : ℝ → ℝ} (hm : Measurable f)
    {a s : ℝ} (has : a ≤ s) (hf : IntegrableOn f (Ioo a s)) (n : ℕ) :
    (∫ r in Ioo a s, f r * (∫ v in Ioo a r, f v) ^ n) =
      (∫ r in Ioo a s, f r) ^ (n + 1) / ((n : ℝ) + 1) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    let F (r : ℝ) := ∫ t in Ioo a r, f t
    let g (r : ℝ) := f r * F r ^ n
    let J := ∫ r in Ioo a s, f r * F r ^ (n + 1)
    have hmF : Measurable F := by
      have hmeas : Measurable (fun p : ℝ × ℝ => if p.2 ∈ Ioo a p.1 then f p.2 else 0) :=
        Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)) (hm.comp measurable_snd) measurable_const
      let g (p : ℝ × ℝ) := if p.2 ∈ Ioo a p.1 then f p.2 else 0
      have heq : F = fun r => ∫ t, g (r, t) := by
        funext r
        change (∫ t in Ioo a r, f t) = _
        rw [← integral_indicator measurableSet_Ioo]
        exact integral_congr_ae (ae_of_all _ fun z => by
          change (Ioo a r).indicator f z = if z ∈ Ioo a r then f z else 0
          by_cases hz : z ∈ Ioo a r
          · rw [indicator_of_mem hz, if_pos hz]
          · rw [indicator_of_notMem hz, if_neg hz])
      rw [heq]
      exact (show Measurable g from hmeas).stronglyMeasurable.integral_prod_right'.measurable
    have hmg : Measurable g := hm.mul (hmF.pow_const n)
    have hfI (r : ℝ) (hr : r ∈ Ioo a s) : |F r| ≤ ∫ v in Ioo a s, |f v| :=
      abs_integral_le_integral_abs.trans (setIntegral_mono_set hf.abs
        (ae_of_all _ fun _ => abs_nonneg _) (Ioo_subset_Ioo_right hr.2.le).eventuallyLE)
    have hg : IntegrableOn g (Ioo a s) :=
      (hf.abs.mul_const ((∫ v in Ioo a s, |f v|) ^ n)).mono' hmg.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
          change |f r * F r ^ n| ≤ _
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hfI r hr) _) (abs_nonneg _))
    have hsplit (r : ℝ) (hr : r ∈ Ioo a s) :
        F s * g r = f r * F r ^ (n + 1) + g r * ∫ t in Ioo r s, f t := by
      have he := integral_Ioo_split hr.1.le hr.2.le hf
      change F r + (∫ t in Ioo r s, f t) = F s at he
      rw [← he, pow_succ]
      dsimp [g]
      ring
    have hJ : IntegrableOn (fun r => f r * F r ^ (n + 1)) (Ioo a s) :=
      (hf.abs.mul_const ((∫ v in Ioo a s, |f v|) ^ (n + 1))).mono'
        (hm.mul (hmF.pow_const (n + 1))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hfI r hr) _) (abs_nonneg _))
    have htail : IntegrableOn (fun r => g r * ∫ t in Ioo r s, f t) (Ioo a s) := by
      refine ((hg.const_mul (F s)).sub hJ).congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
      have h := hsplit r hr
      change F s * g r - f r * F r ^ (n + 1) = _
      linarith
    have hbase := ih has hf
    change (∫ r in Ioo a s, g r) = F s ^ (n + 1) / ((n : ℝ) + 1) at hbase
    have hcompress : (∫ r in Ioo a s, g r * ∫ t in Ioo r s, f t) = J / ((n : ℝ) + 1) := by
      rw [integral_ordered_pair_swap hmg hm hg hf]
      have he (r : ℝ) (hr : r ∈ Ioo a s) :
          f r * (∫ v in Ioo a r, g v) = (f r * F r ^ (n + 1)) / ((n : ℝ) + 1) := by
        rw [show (∫ v in Ioo a r, g v) = F r ^ (n + 1) / ((n : ℝ) + 1) from
          ih hr.1.le (hf.mono_set (Ioo_subset_Ioo_right hr.2.le))]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo he, integral_div]
    have he : F s * (F s ^ (n + 1) / ((n : ℝ) + 1)) = J + J / ((n : ℝ) + 1) := by
      rw [← hbase, ← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hsplit,
        integral_add hJ htail, hcompress]
    change J = F s ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1)
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hn' : 0 < ((n : ℝ) + 1) + 1 := by positivity
    apply (eq_div_iff hn'.ne').mpr
    field_simp [hn.ne'] at he
    linarith

end SBM
