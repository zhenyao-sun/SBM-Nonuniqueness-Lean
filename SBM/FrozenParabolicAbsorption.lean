import SBM.PointSourceParabolicScaling

open MeasureTheory

namespace SBM

/-- Space translation commutes with the heat flow. -/
theorem heatFlow_translate (f : ℝ → ℝ) (y t x : ℝ) :
    heatFlow (fun z => f (y + z)) t x = heatFlow f t (y + x) := by
  by_cases ht : 0 < t
  · simp only [heatFlow, if_pos ht]
    have h := integral_add_left_eq_self (μ := volume) (fun z => heatKernel t (y + x - z) * f z) y
    simpa only [add_sub_add_left_eq_sub] using h
  · simp [heatFlow, ht]

/-- The bounded quadratic mild map has its exact parabolic scaling. -/
theorem quadraticAbsorptionMap_parabolic_scale (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (x : ℝ) :
    quadraticAbsorptionMap (fun z => a ^ 2 * f (a * z))
      (fun p => a ^ 2 * u (a ^ 2 * p.1, a * p.2)) 0 t x =
      a ^ 2 * quadraticAbsorptionMap f u 0 (a ^ 2 * t) (a * x) := by
  let g (p : ℝ × ℝ) := u p ^ 2
  have hs : (fun p : ℝ × ℝ => (a ^ 2 * u (a ^ 2 * p.1, a * p.2)) ^ 2) =
      fun p => (a ^ 2) ^ 2 * g (a ^ 2 * p.1, a * p.2) := by
    funext p
    dsimp [g]
    ring
  simp only [quadraticAbsorptionMap, sub_zero]
  rw [hs, heatFlow_const_mul (fun z => f (a * z)), heatFlow_parabolic_scale f ha,
    heatDuhamel_const_mul, heatDuhamel_parabolic_scale g ha ht]
  have hpow : (a ^ 2) ^ 2 * (a ^ 2)⁻¹ = a ^ 2 := by field_simp
  simp only [g, ← mul_assoc, hpow]
  ring

/-- Space translation of a bounded quadratic mild test changes only
its spatial center. -/
theorem quadraticAbsorptionMap_translate (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (y : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    quadraticAbsorptionMap (fun z => f (y + z)) (fun p => u (p.1, y + p.2)) 0 t x =
      quadraticAbsorptionMap f u 0 t (y + x) := by
  simp only [quadraticAbsorptionMap, sub_zero, heatDuhamel_eq_intervalIntegral _ ht]
  rw [heatFlow_translate]
  congr 1
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  exact heatFlow_translate (fun z => u (r, z) ^ 2) y (t - r) x

end SBM
