import SBM.OrnsteinUhlenbeckSpectralBounds

open MeasureTheory Set

namespace SBM

/-- Every row of the positive-time killed kernel is in Gaussian (L^2). -/
theorem ouKilledReferenceKernel_row_memLp_two {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (ouKilledReferenceKernel F B t x) 2 pointSourceStandardGaussian := by
  have hmap : Measurable (fun y : ℝ => (t, x, y)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm : Measurable (ouKilledReferenceKernel F B t x) :=
    Measurable.comp
      (g := fun p : ℝ × ℝ × ℝ => ouKilledReferenceKernel F B p.1 p.2.1 p.2.2)
      (f := fun y : ℝ => (t, x, y)) (measurable_ouKilledReferenceKernel (F := F) hF hFB) hmap
  have hi : Integrable (fun y => freeOUReferenceKernel t x y ^ 2) pointSourceStandardGaussian := by
    refine (integrable_freeOUReferenceKernel_mul ht ht x x).congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [freeOUReferenceKernel_symm ht y x, pow_two]
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine hi.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  obtain ⟨hlo, hhi⟩ := ouKilledReferenceKernel_bounds hF hFB ht x y
  have h₀ : 0 ≤ ouKilledReferenceKernel F B t x y :=
    (mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos ht x y).le).trans hlo
  rw [Real.norm_of_nonneg (sq_nonneg (ouKilledReferenceKernel F B t x y))]
  exact pow_le_pow_left₀ h₀ hhi 2

/-- The constructed kernel improves positivity on the Gaussian (L^2)
space at every strictly positive time. -/
theorem integral_ouKilledReferenceKernel_mul_pos {F f : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t)
    (hf : MemLp f 2 pointSourceStandardGaussian)
    (hf₀ : 0 ≤ᵐ[pointSourceStandardGaussian] f)
    (hf₁ : 0 < pointSourceStandardGaussian (Function.support f)) (x : ℝ) :
    0 < ∫ y, ouKilledReferenceKernel F B t x y * f y ∂pointSourceStandardGaussian := by
  have hk (y : ℝ) : 0 < ouKilledReferenceKernel F B t x y :=
    (mul_pos (Real.exp_pos _) (freeOUReferenceKernel_pos ht x y)).trans_le
      (ouKilledReferenceKernel_bounds hF hFB ht x y).1
  have hi : Integrable (fun y => ouKilledReferenceKernel F B t x y * f y)
      pointSourceStandardGaussian :=
    (ouKilledReferenceKernel_row_memLp_two hF hFB ht x).integrable_mul hf
  have hp : ∀ᵐ y ∂pointSourceStandardGaussian, 0 ≤ ouKilledReferenceKernel F B t x y * f y :=
    hf₀.mono fun y hy => mul_nonneg (hk y).le hy
  apply (integral_pos_iff_support_of_nonneg_ae hp hi).mpr
  have he : Function.support (fun y => ouKilledReferenceKernel F B t x y * f y) =
      Function.support f := by
    ext y
    simp [Function.mem_support, (hk y).ne']
  exact he ▸ hf₁

end SBM
