import SBM.OrnsteinUhlenbeckCompactOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem gaussianL2_product_memLp (f g : GaussianL2) :
    MemLp (fun p : ℝ × ℝ => g p.1 * f p.2) 2
      (pointSourceStandardGaussian.prod pointSourceStandardGaussian) := by
  have hm : Measurable (fun p : ℝ × ℝ => g p.1 * f p.2) :=
    ((Lp.stronglyMeasurable g).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simp_rw [mul_pow]
  exact (Lp.memLp g).integrable_sq.mul_prod (Lp.memLp f).integrable_sq

private theorem ouKilledL2Operator_inner_eq_integral {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (f g : GaussianL2) :
    ⟪ouKilledL2Operator hF hFB ht f, g⟫_ℝ =
      ∫ p, ouKilledReferenceKernel F B t p.1 p.2 * (g p.1 * f p.2)
        ∂(pointSourceStandardGaussian.prod pointSourceStandardGaussian) := by
  have hi : Integrable (fun p => ouKilledReferenceKernel F B t p.1 p.2 * (g p.1 * f p.2))
      (pointSourceStandardGaussian.prod pointSourceStandardGaussian) :=
    (ouKilledReferenceKernel_memLp_two hF hFB ht).1.integrable_mul (gaussianL2_product_memLp f g)
  rw [L2.inner_def, integral_prod _ hi]
  refine integral_congr_ae ((ouKilledL2Operator_apply_ae hF hFB ht f).mono fun x hx => ?_)
  change ⟪(ouKilledL2Operator hF hFB ht f) x, g x⟫_ℝ = _
  rw [hx]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem isSelfAdjoint_ouKilledL2Operator {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) :
    IsSelfAdjoint (ouKilledL2Operator hF hFB ht) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪ouKilledL2Operator hF hFB ht f, g⟫_ℝ = ⟪f, ouKilledL2Operator hF hFB ht g⟫_ℝ
  rw [real_inner_comm (ouKilledL2Operator hF hFB ht g) f, ouKilledL2Operator_inner_eq_integral hF hFB ht f g,
    ouKilledL2Operator_inner_eq_integral hF hFB ht g f]
  rw [← integral_prod_swap (fun p : ℝ × ℝ => ouKilledReferenceKernel F B t p.1 p.2 * (f p.1 * g p.2))]
  exact integral_congr_ae (ae_of_all _ fun p => by
    dsimp only [Function.comp_def, Prod.swap]
    rw [ouKilledReferenceKernel_symm hF hFB ht p.2 p.1, mul_comm (g p.1)])

private theorem memLp_freeOUReferenceKernel_row {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (freeOUReferenceKernel t x) 2 pointSourceStandardGaussian := by
  have hu : ∀ y, ouKilledReferenceKernel (fun _ => 0) 0 t x y = freeOUReferenceKernel t x y := by
    intro y
    have h := ouKilledReferenceKernel_bounds (measurable_const (a := (0 : ℝ)))
      (fun _ => ⟨le_rfl, le_rfl⟩ : ∀ _ : ℝ, (0 : ℝ) ∈ Icc 0 0) ht x y
    simpa using le_antisymm h.2 (show freeOUReferenceKernel t x y ≤ _ by simpa using h.1)
  rw [← funext hu]
  exact ouKilledReferenceKernel_row_memLp_two measurable_const (fun _ => ⟨le_rfl, le_rfl⟩) ht x

private theorem ouKilled_double_apply_integrable {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (f : GaussianL2) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      ouKilledReferenceKernel F B s x p.1 * ouKilledReferenceKernel F B t p.1 p.2 * f p.2)
      (pointSourceStandardGaussian.prod pointSourceStandardGaussian) := by
  let K := ouKilledReferenceKernel F B
  let G := fun p : ℝ × ℝ => freeOUReferenceKernel s x p.1 * freeOUReferenceKernel t p.1 p.2 * |f p.2|
  have harg (z : ℝ) : Measurable (fun y : ℝ => (z, x, y)) := by fun_prop
  have harg₂ (z : ℝ) : Measurable (fun p : ℝ × ℝ => (z, p.1, p.2)) := by fun_prop
  have hG : Integrable G (pointSourceStandardGaussian.prod pointSourceStandardGaussian) := by
    have hm : Measurable G := by
      change Measurable (fun p : ℝ × ℝ =>
        freeOUReferenceKernel s x p.1 * freeOUReferenceKernel t p.1 p.2 * |f p.2|)
      exact (((measurable_freeOUReferenceKernel.comp (harg s)).comp measurable_fst).mul
        (measurable_freeOUReferenceKernel.comp (harg₂ t))).mul
        ((Lp.stronglyMeasurable f).measurable.abs.comp measurable_snd)
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun y => ?_), ?_⟩
    · exact (integrable_freeOUReferenceKernel_mul hs ht x y).mul_const |f y|
    · have hEq (y : ℝ) : (∫ z, ‖G (z, y)‖ ∂pointSourceStandardGaussian) =
          freeOUReferenceKernel (s + t) x y * |f y| := by
        have hPos (z : ℝ) : 0 ≤ G (z, y) :=
          mul_nonneg (mul_nonneg (freeOUReferenceKernel_pos hs x z).le
            (freeOUReferenceKernel_pos ht z y).le) (abs_nonneg _)
        simp_rw [Real.norm_of_nonneg (hPos _), G, integral_mul_const,
          integral_freeOUReferenceKernel_mul hs ht]
      simp_rw [hEq]
      exact (memLp_freeOUReferenceKernel_row (add_pos hs ht) x).integrable_mul ((Lp.memLp f).abs)
  have hK := measurable_ouKilledReferenceKernel hF hFB
  have hm : Measurable (fun p : ℝ × ℝ => K s x p.1 * K t p.1 p.2 * f p.2) := by
    have h₁ := Measurable.comp
      (g := fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2)
      (f := fun y : ℝ => (s, x, y)) hK (harg s)
    have h₂ := Measurable.comp
      (g := fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × ℝ => (t, p.1, p.2)) hK (harg₂ t)
    exact ((h₁.comp measurable_fst).mul h₂).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  refine hG.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hpos {r : ℝ} (hr : 0 < r) (a b : ℝ) : 0 ≤ K r a b :=
    (mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos hr a b).le).trans
      (ouKilledReferenceKernel_bounds hF hFB hr a b).1
  change ‖K s x p.1 * K t p.1 p.2 * f p.2‖ ≤ G p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (mul_nonneg (hpos hs x p.1) (hpos ht p.1 p.2))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (ouKilledReferenceKernel_bounds hF hFB hs x p.1).2
      (ouKilledReferenceKernel_bounds hF hFB ht p.1 p.2).2
      (hpos ht p.1 p.2) (freeOUReferenceKernel_pos hs x p.1).le) (abs_nonneg _)

theorem ouKilledL2Operator_comp {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (ouKilledL2Operator hF hFB hs).comp (ouKilledL2Operator hF hFB ht) =
      ouKilledL2Operator hF hFB (add_pos hs ht) := by
  ext1 f
  apply Lp.ext
  let K := ouKilledReferenceKernel F B
  let Tf := ouKilledL2Operator hF hFB ht f
  filter_upwards [ouKilledL2Operator_apply_ae hF hFB hs Tf,
    ouKilledL2Operator_apply_ae hF hFB (add_pos hs ht) f] with x hx hy
  rw [ContinuousLinearMap.comp_apply, hx, hy]
  change (∫ z, K s x z * Tf z ∂pointSourceStandardGaussian) =
    ∫ y, K (s + t) x y * f y ∂pointSourceStandardGaussian
  calc
    _ = ∫ z, ∫ y, K s x z * K t z y * f y ∂pointSourceStandardGaussian
        ∂pointSourceStandardGaussian := by
      apply integral_congr_ae
      exact (ouKilledL2Operator_apply_ae hF hFB ht f).mono fun z hz => by
        dsimp only
        rw [show Tf z = _ from hz, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ => by ring)
    _ = ∫ y, ∫ z, K s x z * K t z y * f y ∂pointSourceStandardGaussian
        ∂pointSourceStandardGaussian :=
      integral_integral_swap (ouKilled_double_apply_integrable hF hFB hs ht f x)
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        dsimp only
        rw [integral_mul_const]
        exact congrArg (· * f y) (integral_ouKilledReferenceKernel_mul hF hFB hs ht x y)

/-- The quadratic form of the positive-time compact self-adjoint operator
is nonnegative, by factoring it at the half-time. -/
theorem ouKilledL2Operator_quadratic_nonneg {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (f : GaussianL2) :
    0 ≤ ⟪ouKilledL2Operator hF hFB ht f, f⟫_ℝ := by
  have hh : 0 < t / 2 := by positivity
  let T := ouKilledL2Operator hF hFB hh
  have hT : (T : GaussianL2 →ₗ[ℝ] GaussianL2).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_ouKilledL2Operator hF hFB hh)
  have he : T.comp T = ouKilledL2Operator hF hFB ht := by
    simpa only [add_halves] using ouKilledL2Operator_comp hF hFB hh hh
  rw [← he, ContinuousLinearMap.comp_apply]
  exact (real_inner_self_nonneg (x := T f)).trans_eq (hT (T f) f).symm

/-- The compact killed operator sends a nonzero nonnegative (L^2)
function to a strictly positive function almost everywhere. -/
theorem ouKilledL2Operator_pos_ae {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t)
    {f : GaussianL2} (hf : f ≠ 0) (h₀ : 0 ≤ᵐ[pointSourceStandardGaussian] (f : ℝ → ℝ)) :
    ∀ᵐ x ∂pointSourceStandardGaussian, 0 < ouKilledL2Operator hF hFB ht f x := by
  have hs : 0 < pointSourceStandardGaussian (Function.support (f : ℝ → ℝ)) := by
    apply pos_iff_ne_zero.mpr
    intro h
    apply hf
    apply Lp.ext
    have he : ∀ᵐ y ∂pointSourceStandardGaussian, f y = 0 := by
      rw [ae_iff]
      exact h
    filter_upwards [he, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := pointSourceStandardGaussian)]
      with y hy hz
    exact hy.trans hz.symm
  refine (ouKilledL2Operator_apply_ae hF hFB ht f).mono fun x hx => ?_
  rw [hx]
  exact integral_ouKilledReferenceKernel_mul_pos hF hFB ht (Lp.memLp f) h₀ hs x

end SBM
