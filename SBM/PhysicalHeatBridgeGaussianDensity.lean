import SBM.NonstationaryPointMassBridgeSeries

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SBM

/-- Completing the square in the normalized two-transition heat density
gives the bridge's affine mean and harmonic variance. -/
theorem heatPointMassBridge_density_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y z : ℝ) :
    heatKernel u (x - z) * heatKernel v (z - y) / heatKernel (u + v) (x - y) =
      heatKernel (u * v / (u + v)) ((v * x + u * y) / (u + v) - z) := by
  have h := add_pos hu hv
  let w := u * v / (u + v)
  have hw : 0 < w := by dsimp [w]; positivity
  have hn : Real.sqrt (2 * Real.pi * u) * Real.sqrt (2 * Real.pi * v) =
      Real.sqrt (2 * Real.pi * (u + v)) * Real.sqrt (2 * Real.pi * w) := by
    rw [← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * u by positivity),
      ← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * (u + v) by positivity)]
    congr 1
    dsimp [w]
    field_simp
  have he : -(x - z) ^ 2 / (2 * u) + -(z - y) ^ 2 / (2 * v) =
      -(x - y) ^ 2 / (2 * (u + v)) + -((v * x + u * y) / (u + v) - z) ^ 2 / (2 * w) := by
    dsimp [w]
    field_simp [hu.ne', hv.ne', h.ne']
    ring
  apply (div_eq_iff (heatKernel_pos h _).ne').mpr
  change heatKernel u (x - z) * heatKernel v (z - y) =
    heatKernel w ((v * x + u * y) / (u + v) - z) * heatKernel (u + v) (x - y)
  simp only [heatKernel, if_pos hu, if_pos hv, if_pos hw, if_pos h]
  calc
    _ = (Real.sqrt (2 * Real.pi * u) * Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(x - z) ^ 2 / (2 * u) + -(z - y) ^ 2 / (2 * v)) := by
      rw [Real.exp_add, mul_inv_rev]
      ring
    _ = _ := by rw [hn, he, Real.exp_add, mul_inv_rev]; ring

/-- The normalized two-transition heat marginal is the real Gaussian
with the usual bridge mean and variance. -/
theorem heatPointMassBridgeMarginal_eq_gaussianReal {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (x y : ℝ) :
    heatPointMassBridgeMarginal u v x y =
      gaussianReal ((v * x + u * y) / (u + v)) ((u * v / (u + v)).toNNReal) := by
  have hw : 0 < u * v / (u + v) := by positivity
  have hnn : (u * v / (u + v)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hw).ne'
  rw [heatPointMassBridgeMarginal, gaussianReal_of_var_ne_zero _ hnn]
  congr 1
  funext z
  rw [heatPointMassBridge_density_eq hu hv]
  unfold gaussianPDF
  exact congrArg ENNReal.ofReal (by
    have h := heatKernel_sub_eq_gaussianPDFReal hw ((v * x + u * y) / (u + v)) z
    have hv' : (u * v / (u + v)).toNNReal = ⟨u * v / (u + v), hw.le⟩ :=
      Subtype.ext (Real.coe_toNNReal _ hw.le)
    rwa [hv'])

/-- With elapsed times measured from the initial endpoint, the bridge
transition is a translated independent backward Brownian innovation. -/
theorem map_centeredGaussian_eq_heatPointMassBridgeMarginal {r t : ℝ}
    (hr : 0 < r) (hrt : r < t) (x y : ℝ) :
    (gaussianReal 0 (r * (t - r) / t).toNNReal).map
      (fun e => (y + r / t * (x - y)) + e) =
      heatPointMassBridgeMarginal (t - r) r x y := by
  rw [gaussianReal_map_const_add, zero_add,
    heatPointMassBridgeMarginal_eq_gaussianReal (sub_pos.mpr hrt) hr, sub_add_cancel]
  congr 1
  · have ht : 0 < t := hr.trans hrt
    field_simp
    ring
  · congr 1
    ring

end SBM
