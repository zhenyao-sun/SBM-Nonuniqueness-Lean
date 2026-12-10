import SBM.OrnsteinUhlenbeckBridgeMarginal

open MeasureTheory

namespace SBM

/-- Integration against the Gaussian bridge marginal is the normalized
product of the two free kernels. -/
theorem integral_ouBridgeMarginal {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ)
    (g : ℝ → ℝ) :
    (∫ z, g z ∂ouBridgeMarginal s t x y) =
      (∫ z, freeOUReferenceKernel s x z * freeOUReferenceKernel t z y * g z
        ∂pointSourceStandardGaussian) / freeOUReferenceKernel (s + t) x y := by
  let k := freeOUReferenceKernel
  have hm₁ : Measurable (fun z : ℝ => (s, x, z)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm₂ : Measurable (fun z : ℝ => (t, z, y)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun z => ENNReal.ofReal (k s x z * k t z y / k (s + t) x y)) :=
    (((measurable_freeOUReferenceKernel.comp hm₁).mul
      (measurable_freeOUReferenceKernel.comp hm₂)).div_const _).ennreal_ofReal
  rw [ouBridgeMarginal, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg (freeOUReferenceKernel_pos hs x z).le (freeOUReferenceKernel_pos ht z y).le)
      (freeOUReferenceKernel_pos (add_pos hs ht) x y).le), smul_eq_mul]
    ring

/-- Detailed balance also reverses the finite-time bridge law. -/
theorem ouBridgeMarginal_reverse {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    ouBridgeMarginal s t x y = ouBridgeMarginal t s y x := by
  unfold ouBridgeMarginal
  congr 1
  funext z
  rw [add_comm t s, freeOUReferenceKernel_symm (add_pos hs ht) y x,
    freeOUReferenceKernel_symm ht y z, freeOUReferenceKernel_symm hs z x, mul_comm]

/-- The two-interior-point bridge density, relative to the product Gaussian,
has the one-interior-point bridge density as its first marginal. -/
theorem integral_ouBridge_twoPoint_first {r s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y u : ℝ) :
    (∫ z, freeOUReferenceKernel r x u * freeOUReferenceKernel s u z *
        freeOUReferenceKernel t z y / freeOUReferenceKernel (r + s + t) x y
        ∂pointSourceStandardGaussian) =
      freeOUReferenceKernel r x u * freeOUReferenceKernel (s + t) u y /
        freeOUReferenceKernel (r + (s + t)) x y := by
  simp_rw [mul_assoc (freeOUReferenceKernel r x u)]
  rw [integral_div, integral_const_mul, integral_freeOUReferenceKernel_mul hs ht, add_assoc]

/-- The other marginal of the same two-interior-point bridge density. -/
theorem integral_ouBridge_twoPoint_second {r s t : ℝ} (hr : 0 < r) (hs : 0 < s)
    (x y u : ℝ) :
    (∫ z, freeOUReferenceKernel r x z * freeOUReferenceKernel s z u *
        freeOUReferenceKernel t u y / freeOUReferenceKernel (r + s + t) x y
        ∂pointSourceStandardGaussian) =
      freeOUReferenceKernel (r + s) x u * freeOUReferenceKernel t u y /
        freeOUReferenceKernel (r + s + t) x y := by
  rw [integral_div, integral_mul_const, integral_freeOUReferenceKernel_mul hr hs]

end SBM
