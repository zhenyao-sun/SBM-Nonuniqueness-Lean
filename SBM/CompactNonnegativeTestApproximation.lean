import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SBM

/-- Continuous nonnegative functions can be truncated by bounded
continuous compactly supported tests that eventually agree pointwise. -/
theorem exists_compact_nonnegative_test_approximation {w : ℝ → ℝ}
    (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ n, Continuous (φ n) ∧ Integrable (φ n)) ∧
      (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ min (n : ℝ) (w x)) ∧
      ∀ x, ∀ᶠ n : ℕ in atTop, φ n x = w x := by
  let c (n : ℕ) (x : ℝ) := min 1 (max 0 ((n : ℝ) + 1 - |x|))
  let φ (n : ℕ) (x : ℝ) := min (n : ℝ) (w x) * c n x
  have hC (n : ℕ) : Continuous (φ n) :=
    (continuous_const.min hw).mul
      (continuous_const.min (continuous_const.max (continuous_const.sub continuous_abs)))
  have hcB (n : ℕ) (x : ℝ) : 0 ≤ c n x ∧ c n x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hφB (n : ℕ) (x : ℝ) : 0 ≤ φ n x ∧ φ n x ≤ min (n : ℝ) (w x) := by
    have hp : 0 ≤ min (n : ℝ) (w x) := le_min (Nat.cast_nonneg _) (hw₀ _)
    exact ⟨mul_nonneg hp (hcB n x).1, mul_le_of_le_one_right hp (hcB n x).2⟩
  refine ⟨φ, ?_, hφB, ?_⟩
  · intro n
    refine ⟨hC n, ?_⟩
    let R := (n : ℝ) + 1
    have hD : Integrable ((Icc (-R) R).indicator (fun _ => (n : ℝ))) (volume : Measure ℝ) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp [Real.volume_Icc]))
    refine hD.mono' (hC n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hφB n x).1]
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
      exact (hφB n x).2.trans (min_le_left _ _)
    · have hz : R < |x| := lt_of_not_ge fun he => hx (abs_le.mp he)
      rw [indicator_of_notMem hx]
      have hc : c n x = 0 := by
        dsimp only [c]
        rw [max_eq_left (sub_nonpos.mpr hz.le), min_eq_right zero_le_one]
      simp [φ, hc]
  · intro x
    obtain ⟨n, hn⟩ := exists_nat_ge (max |x| (w x))
    filter_upwards [eventually_ge_atTop n] with k hk
    have hk' := hn.trans (Nat.cast_le.mpr hk)
    have hM := (le_max_right |x| (w x)).trans hk'
    have hX := (le_max_left |x| (w x)).trans hk'
    have hc' : c k x = 1 := min_eq_left ((by linarith : 1 ≤ (k : ℝ) + 1 - |x|).trans (le_max_right _ _))
    simp [φ, min_eq_right hM, hc']

/-- A nonnegative locally truncated weighted integral with a uniform
bound has an integrable limit under the same measure. -/
theorem integrable_nonnegative_mul_of_compact_test_bounds
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z w : Ω → ℝ} (hZ : Integrable Z μ) (hZ₀ : 0 ≤ᵐ[μ] Z)
    (hw : Measurable w) (hw₀ : ∀ p, 0 ≤ w p)
    {φ : ℕ → Ω → ℝ} (hφ : ∀ n, Measurable (φ n))
    (hφB : ∀ n p, 0 ≤ φ n p ∧ φ n p ≤ n)
    (hφLim : ∀ p, ∀ᶠ n : ℕ in atTop, φ n p = w p)
    {C : ℝ} (hBounds : ∀ n, (∫ p, Z p * φ n p ∂μ) ≤ C) :
    Integrable (fun p => Z p * w p) μ ∧ (∫ p, Z p * w p ∂μ) ≤ C := by
  let f (n : ℕ) (p : Ω) := Z p * φ n p
  have hfi (n : ℕ) : Integrable (f n) μ :=
    hZ.bdd_mul (hφ n).aestronglyMeasurable ⟨n, fun p => by
      rw [Real.norm_of_nonneg (hφB n p).1]
      exact (hφB n p).2⟩ |>.congr (ae_of_all _ fun _ => mul_comm _ _)
  have hf₀ (n : ℕ) : 0 ≤ᵐ[μ] f n := hZ₀.mono fun p hp => mul_nonneg hp (hφB n p).1
  have hEq (p : Ω) : ENNReal.ofReal (Z p * w p) = liminf (fun n => ENNReal.ofReal (f n p)) atTop :=
    (tendsto_const_nhds.congr' ((hφLim p).mono fun _ h => by simp only [f, h])).liminf_eq.symm
  have hInt : (∫⁻ p, ENNReal.ofReal (Z p * w p) ∂μ) ≤ ENNReal.ofReal C := by
    simp_rw [hEq]
    exact (lintegral_liminf_le' fun n => (hfi n).aemeasurable.ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (hf₀ n)]
        exact ENNReal.ofReal_le_ofReal (hBounds n)))
  have hz : ∀ᵐ p ∂μ, 0 ≤ Z p * w p := hZ₀.mono fun p hp => mul_nonneg hp (hw₀ p)
  have hi : Integrable (fun p => Z p * w p) μ :=
    ⟨hZ.aestronglyMeasurable.mul hw.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hz).2 (hInt.trans_lt ENNReal.ofReal_lt_top)⟩
  have hC : 0 ≤ C := (integral_nonneg_of_ae (hf₀ 0)).trans (hBounds 0)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hz] at hInt
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hInt

end SBM
