import SBM.SelectionInteriorCutoff
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Set

namespace SBM

/-- A bounded start-measurable center can be replaced, on finitely
many start-measurable cells, by a center within a prescribed distance. -/
theorem bounded_center_finite_approximation {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℝ} (hX : Measurable X) {R ε : ℝ} (hε : 0 < ε)
    (hR : ∀ ω, |X ω| ≤ R) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ (range Y).Finite ∧
      ∀ ω, |X ω - Y ω| ≤ ε := by
  let k (ω : Ω) : ℤ := ⌊X ω / ε⌋
  let Y (ω : Ω) := (k ω : ℝ) * ε
  have hk : Measurable k := Int.measurable_floor.comp (hX.div_const ε)
  have hY : Measurable Y := ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hk).mul_const ε
  let T := Icc (⌊-R / ε⌋ : ℤ) ⌊R / ε⌋
  have hkT (ω : Ω) : k ω ∈ T :=
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hR ω)).1 hε.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hR ω)).2 hε.le)⟩
  have hT : T.Finite := Set.finite_Icc _ _
  refine ⟨Y, hY, (hT.image (fun k : ℤ => (k : ℝ) * ε)).subset ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact ⟨k ω, hkT ω, rfl⟩
  · intro ω
    have hu : (k ω : ℝ) ≤ X ω / ε := Int.floor_le _
    have hv : X ω / ε < (k ω : ℝ) + 1 := Int.lt_floor_add_one _
    have hu' := (le_div_iff₀ hε).1 hu
    have hv' := (div_lt_iff₀ hε).1 hv
    dsimp only [Y]
    rw [abs_of_nonneg (sub_nonneg.mpr hu')]
    linarith

/-- Moving the center by at most a diffusive step preserves the
incoming exponential moment with half the exponent. -/
theorem exp_gapWeight_move_center_le {m b x y z : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (hxy : |x - y| ≤ Real.sqrt m) :
    Real.exp (b * (z - y) ^ 2 / m) ≤ Real.exp (2 * b) * Real.exp (2 * b * (z - x) ^ 2 / m) := by
  have hSq := pow_le_pow_left₀ (abs_nonneg (x - y)) hxy 2
  rw [sq_abs, Real.sq_sqrt hm.le] at hSq
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hm).2
  have hShift : (z - y) ^ 2 ≤ 2 * (z - x) ^ 2 + 2 * m := by
    nlinarith [sq_nonneg ((z - x) - (x - y))]
  have h := mul_le_mul_of_nonneg_left hShift hb
  field_simp [hm.ne']
  linarith

/-- Moving the center by a diffusive step keeps the lower-field
screen under a wider Gaussian envelope at every larger scale. -/
theorem gaussian_screen_move_center_le {m h b x y z : ℝ}
    (hm : 0 < m) (hh : m ≤ h) (hb : 0 ≤ b) (hxy : |x - y| ≤ Real.sqrt m) :
    Real.exp (-b * (z - y) ^ 2 / h) ≤ Real.exp b *
      Real.exp (-(b / 2) * (z - x) ^ 2 / h) := by
  have hh₀ := hm.trans_le hh
  have hSq := pow_le_pow_left₀ (abs_nonneg (x - y)) hxy 2
  rw [sq_abs, Real.sq_sqrt hm.le] at hSq
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hh₀).2
  have hShift : (z - x) ^ 2 / 2 ≤ (z - y) ^ 2 + h := by
    nlinarith [sq_nonneg ((z - y) - (y - x))]
  have h := mul_le_mul_of_nonneg_left hShift hb
  field_simp [hh₀.ne']
  linarith

/-- Source boxes centered at the discretized point only enlarge the
original box by one moving radius. -/
theorem moving_source_box_move_center {m h θ x y z L : ℝ}
    (hm : 0 < m) (hh : m ≤ h) (hh₁ : h ≤ 1)
    (hθ : θ ≤ 1 / 2) (hxy : |x - y| ≤ Real.sqrt m)
    (hz : |z - y| ≤ L * h ^ θ) : |z - x| ≤ (L + 1) * h ^ θ := by
  have hr : Real.sqrt m ≤ h ^ θ := by
    refine (Real.sqrt_le_sqrt hh).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge (hm.trans_le hh) hh₁ hθ
  calc
    _ ≤ |z - y| + |y - x| := by simpa using abs_add_le (z - y) (y - x)
    _ ≤ L * h ^ θ + h ^ θ := add_le_add hz ((abs_sub_comm y x).trans_le (hxy.trans hr))
    _ = _ := by ring

end SBM
