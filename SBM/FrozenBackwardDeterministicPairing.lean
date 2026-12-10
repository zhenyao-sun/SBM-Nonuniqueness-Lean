import SBM.HeatDuhamelSemigroup
import SBM.TestedFreeHeat

open MeasureTheory Set Filter

namespace SBM

open private tested_heatFlow_symm from SBM.TestedFreeHeat

/-- If two endpoint tests and their moving source satisfy the backward
heat restart identity, their pairing with a freely evolving integrable
field has the corresponding exact time-integrated source. -/
theorem frozenBackward_pairing_restart
    {f u v : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    (hu : Measurable u) (hv : Measurable v)
    {B : ℝ} (hvB : ∀ x, |v x| ≤ B) {a b : ℝ} (hab : a ≤ b)
    {D : ℝ × ℝ → ℝ} (hD : Measurable D) {C : ℝ}
    (hDB : ∀ p, |D p| ≤ C)
    (hRestart : ∀ x, heatFlow v (b - a) x - u x =
      ∫ s in a..b, heatFlow (fun y => D (s, y)) (s - a) x) :
    (∫ x, v x * heatFlow f (b - a) x) - (∫ x, u x * f x) =
      ∫ s in a..b, ∫ x, D (s, x) * heatFlow f (s - a) x := by
  let ν := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let J (p : ℝ × ℝ) := heatFlow (fun y => D (p.1, y)) (p.1 - a) p.2
  have hJm : Measurable J := by
    have hD' : Measurable (fun p : ℝ × ℝ => D (-p.1, p.2)) :=
      hD.comp (measurable_fst.neg.prodMk measurable_snd)
    have h := (measurable_heatFlow_source_varying hD' (-a)).comp
      (measurable_snd.prodMk measurable_fst.neg)
    simpa only [Function.comp_def, neg_neg, neg_sub_neg, J] using h
  have hJ (s x : ℝ) : |J (s, x)| ≤ C :=
    abs_heatFlow_le (hD.comp (measurable_const.prodMk measurable_id)) (fun y => hDB (s, y)) _ _
  have hI : Integrable (fun p => J p * f p.2) (ν.prod volume) := by
    refine ((integrable_const C).mul_prod hfI.abs).mono'
      (hJm.mul (hf.comp measurable_snd)).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hJ z.1 z.2) (abs_nonneg _)
  have huB (x : ℝ) : |u x| ≤ B + C * (b - a) := by
    have hxEq : u x = heatFlow v (b - a) x - ∫ s in a..b, J (s, x) := by
      linarith [hRestart x]
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun s => J (s, x)) (C := C) (fun s _ => by simpa only [Real.norm_eq_abs] using hJ s x)
    rw [hxEq]
    refine (abs_sub _ _).trans (add_le_add (abs_heatFlow_le hv hvB _ _) ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hInt
  have hVi : Integrable (fun x => heatFlow v (b - a) x * f x) :=
    hfI.bdd_mul (((measurable_heatFlow_pair hv).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      ⟨B, fun x => (Real.norm_eq_abs _).trans_le (abs_heatFlow_le hv hvB _ _)⟩
  have hUi : Integrable (fun x => u x * f x) :=
    hfI.bdd_mul hu.aestronglyMeasurable ⟨B + C * (b - a), fun x => (Real.norm_eq_abs _).trans_le (huB x)⟩
  rw [tested_heatFlow_symm hf hfI hv hvB (b - a), ← integral_sub hVi hUi]
  have hEq : (∫ x, heatFlow v (b - a) x * f x - u x * f x) =
      ∫ x, ∫ s, J (s, x) * f x ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change heatFlow v (b - a) x * f x - u x * f x = _
      rw [← sub_mul, hRestart, intervalIntegral.integral_of_le hab]
      change (∫ s, J (s, x) ∂ν) * f x = ∫ s, J (s, x) * f x ∂ν
      rw [integral_mul_const]
  change (∫ x, heatFlow v (b - a) x * f x - u x * f x) = _
  rw [hEq, ← integral_integral_swap hI, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards with s
  exact (tested_heatFlow_symm hf hfI (hD.comp (measurable_const.prodMk measurable_id))
    (fun y => hDB (s, y)) (s - a)).symm

end SBM
