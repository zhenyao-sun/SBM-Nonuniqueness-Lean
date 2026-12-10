import SBM.SelectionScreenedHeat
import SBM.MeasurableProposalDensity
import SBM.PointSourceParabolicScaling
import SBM.FrozenParabolicAbsorption

open MeasureTheory Set
open SBM.SelectionScreenedHeat SBM.SelectionSampler

namespace SBM

/-- Heat scaling in the source coordinates, including the field
amplitude `√m`. -/
theorem selected_incoming_heat_rescale {m : ℝ} (hm : 0 < m)
    (v : ℝ → ℝ) (c r y : ℝ) :
    heatFlow (fun z => v (c + Real.sqrt m * z) / Real.sqrt m) r y =
      heatFlow v (m * r) (c + Real.sqrt m * y) / Real.sqrt m := by
  have ha := Real.sqrt_pos.mpr hm
  have hf : (fun z => v (c + Real.sqrt m * z) / Real.sqrt m) =
      (fun z => (Real.sqrt m)⁻¹ * v (c + Real.sqrt m * z)) := by
    ext z
    rw [div_eq_mul_inv, mul_comm]
  rw [hf, heatFlow_const_mul, heatFlow_parabolic_scale (fun z => v (c + z)) ha,
    Real.sq_sqrt hm.le, heatFlow_translate, div_eq_mul_inv, mul_comm]

/-- On the finest Gaussian screen the incoming heat pairing is at
most a fixed multiple of `√m r⁻¹/²` throughout the source support. -/
theorem selected_incoming_heat_upper {m b C c r x : ℝ} (hm : 0 < m)
    {v : ℝ → ℝ} (hv : Integrable v) (hv₀ : ∀ y, 0 ≤ v y)
    (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hx : |x - c| ≤ 2 * Real.sqrt m) (hScreen : rowGaussianAverage b m v c ≤ C) :
    heatFlow v (m * r) x ≤ Real.sqrt m *
      ((((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * b)) * C) * r ^ (-(1 / 2 : ℝ))) := by
  let a := Real.sqrt m
  have ha : 0 < a := Real.sqrt_pos.mpr hm
  let g (z : ℝ) := v (c + a * z) / a
  let y := (x - c) / a
  have hy : |y| ≤ 2 := by
    dsimp [y]
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    exact hx
  have hX : c + a * y = x := by dsimp [y]; field_simp; ring
  have hI : Integrable g := ((integrable_comp_mul_left_iff (fun z => v (c + z)) ha.ne').2
    (hv.comp_add_left c)).div_const _
  have hs : (∫ z, Real.exp (-b * z ^ 2) * g z) ≤ C := by
    rw [show (∫ z, Real.exp (-b * z ^ 2) * g z) =
      m⁻¹ * ∫ z, Real.exp (-b * (z - c) ^ 2 / m) * v z from rescaled_screen_gaussian hm c b v]
    simpa only [rowGaussianAverage, max_eq_left (hv₀ _)] using hScreen
  have h := heatFlow_screen_upper hI (fun z => div_nonneg (hv₀ _) ha.le) hb₀ hb hr hy hs
  change heatFlow (fun z => v (c + Real.sqrt m * z) / Real.sqrt m) r y ≤ _ at h
  rw [selected_incoming_heat_rescale hm, show c + Real.sqrt m * y = x from hX] at h
  exact (div_le_iff₀ ha).mp h |>.trans_eq (mul_comm _ _)

/-- The initial mass screen gives a uniform lower incoming heat
pairing on the inner occupation rectangle. -/
theorem selected_incoming_heat_lower {m l c r x : ℝ} (hm : 0 < m)
    {v : ℝ → ℝ} (hv : Integrable v) (hv₀ : ∀ y, 0 ≤ v y)
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hx : |x - c| ≤ Real.sqrt m)
    (hScreen : l * m ≤ rowLocalMass m v c) :
    Real.sqrt m * (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)) * l) ≤
      heatFlow v (m * r) x := by
  let a := Real.sqrt m
  have ha : 0 < a := Real.sqrt_pos.mpr hm
  let g (z : ℝ) := v (c + a * z) / a
  let y := (x - c) / a
  have hy : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by
    dsimp [y]
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
    exact hx)
  have hX : c + a * y = x := by dsimp [y]; field_simp; ring
  have hI : Integrable g := ((integrable_comp_mul_left_iff (fun z => v (c + z)) ha.ne').2
    (hv.comp_add_left c)).div_const _
  have hs : l ≤ ∫ z in Icc (-1 : ℝ) 1, g z := by
    change l ≤ ∫ z in Icc (-1 : ℝ) 1, v (c + Real.sqrt m * z) / Real.sqrt m
    rw [rescaled_screen_mass hm]
    have h : l * m ≤ ∫ z in Icc (c - Real.sqrt m) (c + Real.sqrt m), v z := by
      simpa only [rowLocalMass, max_eq_left (hv₀ _)] using hScreen
    rw [mul_comm m⁻¹, ← div_eq_mul_inv]
    exact (le_div_iff₀ hm).mpr h
  have h := heatFlow_occupation_lower hI (fun z => div_nonneg (hv₀ _) ha.le) hs hr hy
  change _ ≤ heatFlow (fun z => v (c + Real.sqrt m * z) / Real.sqrt m) r y at h
  rw [selected_incoming_heat_rescale hm, show c + Real.sqrt m * y = x from hX] at h
  exact (mul_comm _ _).trans_le ((le_div_iff₀ ha).mp h)

end SBM
