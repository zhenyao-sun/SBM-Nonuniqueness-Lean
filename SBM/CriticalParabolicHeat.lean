import SBM.FrozenParabolicAbsorption
import SBM.FrozenParabolicPairings

open MeasureTheory

namespace SBM

/-- A centered spatial test commutes with the change from physical to
unit heat time. -/
theorem heatFlow_centered_parabolic_test (φ : ℝ → ℝ) {m : ℝ} (hm : 0 < m)
    (s center y : ℝ) :
    heatFlow (fun z => φ ((z - center) / Real.sqrt m)) s y =
      heatFlow φ (s / m) ((y - center) / Real.sqrt m) := by
  let h := Real.sqrt m
  have hh : 0 < h := Real.sqrt_pos.mpr hm
  let ψ (z : ℝ) := φ ((z - center) / h)
  let f (z : ℝ) := ψ (center + z)
  have hf : (fun z => f (h * z)) = φ := by
    funext z
    dsimp [f, ψ]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']
  have ht : h ^ 2 * (s / m) = s := by rw [show h ^ 2 = m from Real.sq_sqrt hm.le]; field_simp
  have hc : center + h * ((y - center) / h) = y := by rw [mul_div_cancel₀ _ hh.ne']; ring
  have he := heatFlow_parabolic_scale f hh (s / m) ((y - center) / h)
  rw [hf, ht] at he
  change heatFlow ψ s y = _
  rw [he, show f = (fun z => ψ (center + z)) from rfl, heatFlow_translate, hc]

end SBM
