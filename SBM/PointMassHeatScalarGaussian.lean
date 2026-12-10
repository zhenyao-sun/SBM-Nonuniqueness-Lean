import SBM.PointMassHeatRestart

open MeasureTheory Set

namespace SBM

/-- A scalar multiple of a free Gaussian is a mild heat solution with
source given by the derivative of its scalar factor. This can be used
for deterministic comparison with time-only killing. -/
theorem scalarGaussian_mild {E L : ℝ → ℝ} {a c s : ℝ}
    (hac : a < c) (hcs : c ≤ s)
    (hL : ContinuousOn L (Icc c s))
    (hd : ∀ r ∈ Icc c s, HasDerivAt E (L r) r) (y x : ℝ) :
    E s * heatKernel (s - a) (x - y) =
      heatFlow (fun z => E c * heatKernel (c - a) (z - y)) (s - c) x +
        heatDuhamel (fun p => L p.1 * heatKernel (p.1 - a) (p.2 - y)) c s x := by
  rcases hcs.eq_or_lt with h | hcs
  · subst s
    simp [heatFlow, heatDuhamel]
  have hfree (r : ℝ) (har : a < r) (hrs : r < s) (e : ℝ) :
      heatFlow (fun z => e * heatKernel (r - a) (z - y)) (s - r) x =
        e * heatKernel (s - a) (x - y) := by
    rw [heatFlow_const_mul, heatFlow, if_pos (sub_pos.mpr hrs),
      integral_heatKernel_mul_heatKernel (sub_pos.mpr hrs) (sub_pos.mpr har), sub_add_sub_cancel]
  have hInt : (∫ r in Ioo c s, L r) = E s - E c := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcs.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hd r ?_)
      (hL.intervalIntegrable_of_Icc hcs.le)
    rwa [uIcc_of_le hcs.le] at hr
  rw [hfree c hac hcs, heatDuhamel]
  have he : (∫ r in Ioo c s, heatFlow (fun z => (fun p : ℝ × ℝ => L p.1 *
      heatKernel (p.1 - a) (p.2 - y)) (r, z)) (s - r) x) =
      ∫ r in Ioo c s, L r * heatKernel (s - a) (x - y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    exact hfree r (hac.trans hr.1) hr.2 (L r)
  rw [he, integral_mul_const, hInt]
  ring

end SBM
