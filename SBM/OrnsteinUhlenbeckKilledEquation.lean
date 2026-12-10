import SBM.OrnsteinUhlenbeckKillingSeries

open MeasureTheory Set

namespace SBM

/-- The shift in the positive insertion series gives the exponentially
damped mild kernel equation for (L-F). -/
theorem ouKilledReferenceKernel_damped_mild {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKilledReferenceKernel F B t x y =
      Real.exp (-(B * t)) * freeOUReferenceKernel t x y +
        ∫ r in Ioo 0 t, Real.exp (-(B * (t - r))) *
          ∫ z, freeOUReferenceKernel (t - r) x z * (B - F z) *
            ouKilledReferenceKernel F B r z y ∂pointSourceStandardGaussian := by
  let A : ℝ → ℝ := fun z => B - F z
  have hA : Measurable A := measurable_const.sub hF
  have hB := (hFB 0).1.trans (hFB 0).2
  have hAB (z : ℝ) : A z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hFB z).2, sub_le_self _ (hFB z).1⟩
  change Real.exp (-(B * t)) * (∑' n, ouKernelTerm A n t x y) = _
  rw [ouKernelTerm_tsum_eq_free_add_insertion hA hB hAB ht x y, mul_add,
    ouKernelInsertion, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    dsimp only
    have he : Real.exp (-(B * t)) =
        Real.exp (-(B * (t - r))) * Real.exp (-(B * r)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hinner :
        (∫ z, freeOUReferenceKernel (t - r) x z * (B - F z) *
          ouKilledReferenceKernel F B r z y ∂pointSourceStandardGaussian) =
          Real.exp (-(B * r)) *
            ∫ z, freeOUReferenceKernel (t - r) x z * A z *
              (∑' n, ouKernelTerm A n r z y) ∂pointSourceStandardGaussian := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by dsimp only [A, ouKilledReferenceKernel]; ring
    rw [hinner, he, mul_assoc]

end SBM
