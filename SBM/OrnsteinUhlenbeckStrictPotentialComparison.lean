import SBM.OrnsteinUhlenbeckHilbertSemigroup

open MeasureTheory Set
open scoped Nat

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

set_option maxHeartbeats 800000 in
private theorem ouInsertion_integrable_rows {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B) (n : ℕ)
    (t x y : ℝ) :
    let L (r z : ℝ) := freeOUReferenceKernel (t - r) x z * A z * ouKernelTerm A n r z y
    (∀ r ∈ Ioo 0 t, Integrable (L r) pointSourceStandardGaussian) ∧
    IntegrableOn (fun r => ∫ z, L r z ∂pointSourceStandardGaussian) (Ioo 0 t) := by
  let L (r z : ℝ) := freeOUReferenceKernel (t - r) x z * A z * ouKernelTerm A n r z y
  let D := (B * t) ^ n / (n ! : ℝ)
  have hm : Measurable (fun p : ℝ × ℝ => L p.1 p.2) := by
    dsimp only [L]
    have hfree : Measurable (fun p : ℝ × ℝ => (t - p.1, x, p.2)) :=
      (measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
    have hterm : Measurable (fun p : ℝ × ℝ => (p.1, p.2, y)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    exact ((measurable_freeOUReferenceKernel.comp hfree).mul
      (hA.comp measurable_snd)).mul ((measurable_ouKernelTerm hA n).comp hterm)
  have hb (r : ℝ) (hr : r ∈ Ioo 0 t) (z : ℝ) :
      L r z ∈ Icc 0 ((B * D) * (freeOUReferenceKernel (t - r) x z * freeOUReferenceKernel r z y)) := by
    obtain ⟨h₀, h₁⟩ := ouKernelTerm_bounds hA hB hAB n hr.1 z y
    have hcoef : (B * r) ^ n / (n ! : ℝ) ≤ D :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hB hr.1.le) (mul_le_mul_of_nonneg_left hr.2.le hB) _)
        (by positivity)
    have hk := (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) x z).le
    refine ⟨mul_nonneg (mul_nonneg hk (hAB z).1) h₀, ?_⟩
    calc
      L r z ≤ (freeOUReferenceKernel (t - r) x z * B) * (D * freeOUReferenceKernel r z y) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hAB z).2 hk)
          (h₁.trans (mul_le_mul_of_nonneg_right hcoef (freeOUReferenceKernel_pos hr.1 z y).le))
          h₀ (mul_nonneg hk hB)
      _ = _ := by ring
  have hi (r : ℝ) (hr : r ∈ Ioo 0 t) : Integrable (L r) pointSourceStandardGaussian :=
    ((integrable_freeOUReferenceKernel_mul (sub_pos.mpr hr.2) hr.1 x y).const_mul (B * D)).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hb r hr z).1]; exact (hb r hr z).2)
  refine ⟨hi, (integrableOn_const (C := (B * D) * freeOUReferenceKernel t x y)
    (by simp [Real.volume_Ioo])).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun z => (hb r hr z).1)]
  calc
    _ ≤ ∫ z, (B * D) * (freeOUReferenceKernel (t - r) x z * freeOUReferenceKernel r z y)
        ∂pointSourceStandardGaussian :=
      integral_mono (hi r hr)
        ((integrable_freeOUReferenceKernel_mul (sub_pos.mpr hr.2) hr.1 x y).const_mul _)
        (fun z => (hb r hr z).2)
    _ = _ := by
      rw [integral_const_mul, integral_freeOUReferenceKernel_mul (sub_pos.mpr hr.2) hr.1, sub_add_cancel]

private theorem ouKernelTerm_mono_bonus {A D : ℝ → ℝ} (hA : Measurable A) (hD : Measurable D)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B) (hDB : ∀ z, D z ∈ Icc 0 B)
    (had : ∀ z, A z ≤ D z) (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKernelTerm A n t x y ≤ ouKernelTerm D n t x y := by
  induction n generalizing t x y with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨ha₁, ha₂⟩ := ouInsertion_integrable_rows hA hB hAB n t x y
    obtain ⟨hd₁, hd₂⟩ := ouInsertion_integrable_rows hD hB hDB n t x y
    simp only at ha₁ ha₂ hd₁ hd₂
    rw [ouKernelTerm, ouKernelTerm, ouKernelInsertion, ouKernelInsertion]
    refine integral_mono_ae ha₂ hd₂ ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
    refine integral_mono (ha₁ r hr) (hd₁ r hr) fun z => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (had z) (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) x z).le)
      (ih hr.1 z y) (ouKernelTerm_bounds hA hB hAB n hr.1 z y).1
      (mul_nonneg (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) x z).le (hDB z).1)

private theorem integral_lt_of_nonneg_difference {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : f ≤ᵐ[μ] g) {S : Set α} (hS : 0 < μ S)
    (hsub : ∀ x ∈ S, f x < g x) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hp := (integral_pos_iff_support_of_nonneg_ae
    (show 0 ≤ᵐ[μ] g - f from hle.mono fun x hx => sub_nonneg.mpr hx) (hg.sub hf)).mpr
    (hS.trans_le (measure_mono fun x hx => (sub_pos.mpr (hsub x hx)).ne'))
  change 0 < ∫ x, g x - f x ∂μ at hp
  rw [integral_sub hg hf] at hp
  exact sub_pos.mp hp

/-- For a common killing cap, increasing the potential on a set of positive
Gaussian measure strictly decreases the positive-time relative kernel.
The first insertion is strict and every higher insertion is monotone. -/
theorem ouKilledReferenceKernel_lt_of_strictPotential {F G : ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G) {B : ℝ}
    (hFB : ∀ z, F z ∈ Icc 0 B) (hGB : ∀ z, G z ∈ Icc 0 B)
    (hFG : ∀ z, G z ≤ F z) (hstrict : 0 < pointSourceStandardGaussian {z | G z < F z})
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKilledReferenceKernel F B t x y < ouKilledReferenceKernel G B t x y := by
  let A (z : ℝ) := B - F z
  let D (z : ℝ) := B - G z
  have hA : Measurable A := measurable_const.sub hF
  have hD : Measurable D := measurable_const.sub hG
  have hB : 0 ≤ B := (hFB 0).1.trans (hFB 0).2
  have hAB (z : ℝ) : A z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hFB z).2, sub_le_self _ (hFB z).1⟩
  have hDB (z : ℝ) : D z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hGB z).2, sub_le_self _ (hGB z).1⟩
  have hab (z : ℝ) : A z ≤ D z := sub_le_sub_left (hFG z) _
  have hmono n := ouKernelTerm_mono_bonus hA hD hB hAB hDB hab n ht x y
  have hfirst : ouKernelTerm A 1 t x y < ouKernelTerm D 1 t x y := by
    obtain ⟨ha₁, ha₂⟩ := ouInsertion_integrable_rows hA hB hAB 0 t x y
    obtain ⟨hd₁, hd₂⟩ := ouInsertion_integrable_rows hD hB hDB 0 t x y
    simp only [ouKernelTerm] at ha₁ ha₂ hd₁ hd₂ ⊢
    rw [ouKernelInsertion, ouKernelInsertion]
    have hrow (r : ℝ) (hr : r ∈ Ioo 0 t) :
        (∫ z, freeOUReferenceKernel (t - r) x z * A z * freeOUReferenceKernel r z y
          ∂pointSourceStandardGaussian) <
        ∫ z, freeOUReferenceKernel (t - r) x z * D z * freeOUReferenceKernel r z y
          ∂pointSourceStandardGaussian := by
      refine integral_lt_of_nonneg_difference (ha₁ r hr) (hd₁ r hr)
        (ae_of_all _ fun z => ?_) hstrict (fun z hz => ?_)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hab z) (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) x z).le)
          (freeOUReferenceKernel_pos hr.1 z y).le
      · exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left (sub_lt_sub_left hz _) (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) x z))
          (freeOUReferenceKernel_pos hr.1 z y)
    exact integral_lt_of_nonneg_difference ha₂ hd₂
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => (hrow r hr).le)
      (by rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo];
          exact ENNReal.ofReal_pos.mpr (by simpa using ht))
      hrow
  unfold ouKilledReferenceKernel
  exact mul_lt_mul_of_pos_left
    (Summable.tsum_lt_tsum hmono hfirst (summable_ouKernelTerm hA hB hAB ht x y)
      (summable_ouKernelTerm hD hB hDB ht x y)) (Real.exp_pos _)

/-- Strict comparison is preserved by application to a nonzero nonnegative
Gaussian L² vector. -/
theorem ouKilledL2Operator_lt_ae_of_strictPotential {F G : ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G) {B : ℝ}
    (hFB : ∀ z, F z ∈ Icc 0 B) (hGB : ∀ z, G z ∈ Icc 0 B)
    (hFG : ∀ z, G z ≤ F z) (hstrict : 0 < pointSourceStandardGaussian {z | G z < F z})
    {t : ℝ} (ht : 0 < t) {u : GaussianL2} (hne : u ≠ 0)
    (hu : 0 ≤ᵐ[pointSourceStandardGaussian] (u : ℝ → ℝ)) :
    ∀ᵐ x ∂pointSourceStandardGaussian, ouKilledL2Operator hF hFB ht u x <
      ouKilledL2Operator hG hGB ht u x := by
  have hpos : 0 < pointSourceStandardGaussian {y | 0 < u y} := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hle : ∀ᵐ y ∂pointSourceStandardGaussian, u y ≤ 0 := by
      rw [ae_iff]
      simpa only [not_le] using h
    apply hne
    apply Lp.ext
    filter_upwards [hu, hle, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := pointSourceStandardGaussian)]
      with y hy₁ hy₂ hy₀
    exact (le_antisymm hy₂ hy₁).trans hy₀.symm
  filter_upwards [ouKilledL2Operator_apply_ae hF hFB ht u, ouKilledL2Operator_apply_ae hG hGB ht u]
    with x hxF hxG
  rw [hxF, hxG]
  have hk := ouKilledReferenceKernel_lt_of_strictPotential hF hG hFB hGB hFG hstrict ht x
  exact integral_lt_of_nonneg_difference
    ((ouKilledReferenceKernel_row_memLp_two hF hFB ht x).integrable_mul (Lp.memLp u))
    ((ouKilledReferenceKernel_row_memLp_two hG hGB ht x).integrable_mul (Lp.memLp u))
    (hu.mono fun y hy => mul_le_mul_of_nonneg_right (hk y).le hy)
    hpos (fun y hy => mul_lt_mul_of_pos_right (hk y) hy)

end SBM
