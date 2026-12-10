import SBM.SelectionSourceBudget
import SBM.Coefficient
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set
open scoped BigOperators

namespace SBM.SelectionSourceBudget

open SBM.SelectionPacking

/-- Return from centered time-space coordinates to the original field. -/
def originalCoordinates (m : ℝ) (x : ℕ → ℝ) (i : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (gridTime m i + m + z.1, x i + z.2)

theorem originalCoordinates_measurePreserving (m : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    MeasurePreserving (originalCoordinates m x i) sourceVolume sourceVolume :=
  (measurePreserving_add_left volume (gridTime m i + m)).prod (measurePreserving_add_left volume (x i))

/-- The uncentered support cylinder from the stopped interval drift. -/
noncomputable def originalSlot (m : ℝ) (x : ℕ → ℝ) (j : ℕ) : Set (ℝ × ℝ) :=
  Icc (gridTime m j) (gridTime m j + m) ×ˢ
    Icc (x j - 2 * Real.sqrt m) (x j + 2 * Real.sqrt m)

theorem originalCoordinates_mem_slot_iff (m : ℝ) (x : ℕ → ℝ) (i j : ℕ) (z : ℝ × ℝ) :
    originalCoordinates m x i z ∈ originalSlot m x j ↔ z ∈ sourceSlot m x i j := by
  simp only [originalCoordinates, originalSlot, sourceSlot, centeredStart, mem_prod, mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Construct a centered history from uncentered source pieces, without
changing the interval variation integrals. -/
noncomputable def History.ofOriginal {m β K : ℝ} {n i : ℕ}
    (x : ℕ → ℝ) (s : Finset ℕ) (hs : s ⊆ Finset.range n) (hi : i ∈ s)
    (hcost : ∀ a ∈ s, (∑ b ∈ s.filter (· < a), m * gridDistance m x a b ^ (-β)) ≤ K)
    (F : ℕ → ℝ × ℝ → ℝ) (hFi : ∀ j ∈ s, Integrable (F j) sourceVolume)
    (hF : ∀ j ∈ s, ∀ z ∉ originalSlot m x j, F j z = 0)
    (hvar : ∀ j ∈ s, (∫ v in gridTime m j..gridTime m j + m, ∫ y, |F j (v, y)|) ≤ m) :
    History m β K n i where
  centers := x
  selected := s
  selected_le := hs
  center_selected := hi
  costs := hcost
  piece j z := F j (originalCoordinates m x i z)
  integrable_piece j hj := (originalCoordinates_measurePreserving m x i).integrable_comp_of_integrable (hFi j hj)
  support_piece j hj z hz := hF j hj _ fun h => hz ((originalCoordinates_mem_slot_iff ..).mp h)
  variation j hj := by
    let s₀ := gridTime m i + m
    have hy (v : ℝ) : (∫ y, |F j (s₀ + v, x i + y)|) = ∫ y, |F j (s₀ + v, y)| :=
      integral_add_left_eq_self (fun y => |F j (s₀ + v, y)|) (x i)
    change (∫ v in centeredStart m i j..centeredStart m i j + m, ∫ y, |F j (s₀ + v, x i + y)|) ≤ m
    simp_rw [hy]
    rw [intervalIntegral.integral_comp_add_left (fun v => ∫ y, |F j (v, y)|)]
    have hleft : s₀ + centeredStart m i j = gridTime m j := by
      dsimp [s₀, centeredStart]
      ring
    have hright : s₀ + (centeredStart m i j + m) = gridTime m j + m := by
      rw [← add_assoc, hleft]
    rw [hleft, hright]
    exact hvar j hj

/-- Build the history directly from a finite greedy selection and its
uncentered signed source pieces. -/
noncomputable def History.ofAcceptedOriginal {m β K : ℝ} {n i : ℕ}
    (x : ℕ → ℝ) (proposals : Finset ℕ)
    (hi : i ∈ accepted proposals (fun a b => m * gridDistance m x a b ^ (-β)) K n)
    (F : ℕ → ℝ × ℝ → ℝ)
    (hFi : ∀ j ∈ accepted proposals (fun a b => m * gridDistance m x a b ^ (-β)) K n,
      Integrable (F j) sourceVolume)
    (hF : ∀ j ∈ accepted proposals (fun a b => m * gridDistance m x a b ^ (-β)) K n,
      ∀ z ∉ originalSlot m x j, F j z = 0)
    (hvar : ∀ j ∈ accepted proposals (fun a b => m * gridDistance m x a b ^ (-β)) K n,
      (∫ v in gridTime m j..gridTime m j + m, ∫ y, |F j (v, y)|) ≤ m) :
    History m β K n i :=
  History.ofOriginal x _ (fun _ hj => Finset.mem_range.mpr (lt_of_mem_accepted hj)) hi
    (fun _ hj => ((mem_accepted_iff (lt_of_mem_accepted hj)).mp hj).2) F hFi hF hvar

/-- The exact parabolic change of variables for a scalar time-space
integrand on one proposal interval. -/
theorem parabolic_integral_rescale (F : ℝ × ℝ → ℝ) {m : ℝ} (hm : 0 < m) (s x : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ y, F (s + m * r, x + Real.sqrt m * y)) =
      (m * Real.sqrt m)⁻¹ * ∫ v in s..s + m, ∫ y, F (v, y) := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hspace (r : ℝ) :
      (∫ y, F (s + m * r, x + Real.sqrt m * y)) = (Real.sqrt m)⁻¹ * ∫ y, F (s + m * r, y) := by
    rw [Measure.integral_comp_mul_left (fun y : ℝ => F (s + m * r, x + y)),
      integral_add_left_eq_self (fun y => F (s + m * r, y)), abs_of_nonneg (inv_nonneg.mpr hs.le),
      smul_eq_mul]
  simp_rw [hspace]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul (fun v => ∫ y, F (v, y)) hm.ne',
    smul_eq_mul, mul_zero, add_zero, mul_one, mul_inv_rev, mul_assoc]

/-- The regularized coefficient scales with the square root of the
field-amplitude scale. -/
theorem regularizedCoeff_amplitude_scale {a : ℝ} (ha : 0 < a) (η z : ℝ) :
    SBM.regularizedCoeff η z = Real.sqrt a * SBM.regularizedCoeff (η / a) (z / a) := by
  have hmul (v : ℝ) : a * (v / a) = v := by field_simp
  have hpos : a * max (z / a) 0 = max z 0 := by
    rw [mul_max_of_nonneg _ _ ha.le, hmul, mul_zero]
  unfold SBM.regularizedCoeff
  conv_lhs =>
    rw [← hpos, ← hmul η, ← mul_add, Real.sqrt_mul ha.le, Real.sqrt_mul ha.le, ← mul_sub]

/-- The rescaled bump in the archived source construction. -/
noncomputable def sourceBump (m x : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  m ^ (-(1 / 4 : ℝ)) * w ((y - x) / Real.sqrt m)

/-- The field in unit-time parabolic coordinates. -/
noncomputable def rescaledField (m s x : ℝ) (V : ℝ × ℝ → ℝ) (r y : ℝ) : ℝ :=
  V (s + m * r, x + Real.sqrt m * y) / Real.sqrt m

/-- The deterministic identity for `J_m` in the signed source mass
calculation. The scaled bump and coefficient factors cancel. -/
theorem normalized_source_integral_rescale {m : ℝ} (hm : 0 < m) (s x η : ℝ)
    (V : ℝ × ℝ → ℝ) (w : ℝ → ℝ) :
    m ^ (-(3 / 2 : ℝ)) * (∫ v in s..s + m, ∫ y,
      sourceBump m x w y * SBM.regularizedCoeff η (V (v, y))) =
        ∫ r in (0 : ℝ)..1, ∫ y, w y *
          SBM.regularizedCoeff (η / Real.sqrt m) (rescaledField m s x V r y) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hquarter : Real.sqrt (Real.sqrt m) = m ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow (Real.sqrt m), Real.sqrt_eq_rpow m, ← Real.rpow_mul hm.le]
    norm_num
  have hq : m ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.sqrt m) = 1 := by
    rw [hquarter, ← Real.rpow_add hm]
    norm_num
  have hpow : m ^ (-(3 / 2 : ℝ)) = (m * Real.sqrt m)⁻¹ := by
    rw [Real.rpow_neg hm.le]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hm, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow, ← parabolic_integral_rescale
    (fun z => sourceBump m x w z.2 * SBM.regularizedCoeff η (V z)) hm s x]
  refine intervalIntegral.integral_congr fun r _ => integral_congr_ae (ae_of_all _ fun y => ?_)
  change sourceBump m x w (x + Real.sqrt m * y) *
      SBM.regularizedCoeff η (V (s + m * r, x + Real.sqrt m * y)) =
    w y * SBM.regularizedCoeff (η / Real.sqrt m) (rescaledField m s x V r y)
  have hloc : (x + Real.sqrt m * y - x) / Real.sqrt m = y := by
    rw [add_sub_cancel_left]
    field_simp
  rw [regularizedCoeff_amplitude_scale hsm η, sourceBump, hloc]
  unfold rescaledField
  calc
    _ = (m ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.sqrt m)) *
        (w y * SBM.regularizedCoeff (η / Real.sqrt m) (V (s + m * r, x + Real.sqrt m * y) / Real.sqrt m)) := by
      ring
    _ = _ := by rw [hq, one_mul]

end SBM.SelectionSourceBudget
