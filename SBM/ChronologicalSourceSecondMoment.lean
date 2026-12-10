import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory Filter
open scoped BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Orthogonal completed-slot source increments of size at most `C`
have a squared primitive bounded by the number of slots times `C²`.
The partially completed current slot costs only one further `C²`.
No temporal maximal estimate is needed for fixed-time weak tests. -/
theorem chronological_sourcePrimitive_secondMoment (X : ℕ → Ω → ℝ) (R : Ω → ℝ)
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ i, Measurable (X i)) (hp : Measurable R)
    (hBound : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ C)
    (hPartial : ∀ᵐ ω ∂P, |R ω| ≤ C)
    (hOrth : ∀ i j, i < j → (∫ ω, X i ω * X j ω ∂P) = 0) :
    Integrable (fun ω => ((∑ i ∈ Finset.range n, X i ω) + R ω) ^ 2) P ∧
    (∫ ω, ((∑ i ∈ Finset.range n, X i ω) + R ω) ^ 2 ∂P) ≤ 2 * (n + 1) * C ^ 2 := by
  let S (k : ℕ) (ω : Ω) := ∑ i ∈ Finset.range k, X i ω
  have hSq (Y : Ω → ℝ) (hY : Measurable Y) {B : ℝ} (hB : 0 ≤ B)
      (h : ∀ᵐ ω ∂P, |Y ω| ≤ B) : Integrable (fun ω => Y ω ^ 2) P ∧
        (∫ ω, Y ω ^ 2 ∂P) ≤ B ^ 2 := by
    have hle : ∀ᵐ ω ∂P, Y ω ^ 2 ≤ B ^ 2 := h.mono fun ω hω => by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (Y ω)) hB).2 hω
    have hi := Integrable.of_bound (hY.pow_const 2).aestronglyMeasurable (B ^ 2)
      (hle.mono fun ω hω => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    exact ⟨hi, by simpa using integral_mono_ae hi (integrable_const (B ^ 2)) hle⟩
  have hS (k : ℕ) : Measurable (S k) := Finset.measurable_sum _ fun i _ => hX i
  have hSB (k : ℕ) : ∀ᵐ ω ∂P, |S k ω| ≤ k * C := by
    filter_upwards [ae_all_iff.mpr hBound] with ω hω
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using (Finset.sum_le_sum (s := Finset.range k) (fun i _ => hω i)))
  have hProd (i j : ℕ) : Integrable (fun ω => X i ω * X j ω) P := by
    apply Integrable.of_bound ((hX i).mul (hX j)).aestronglyMeasurable (C ^ 2)
    filter_upwards [hBound i, hBound j] with ω hi hj
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) hC
  have hS2 (k : ℕ) : (∫ ω, S k ω ^ 2 ∂P) ≤ k * C ^ 2 := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hSX : Integrable (fun ω => S k ω * X k ω) P := by
        simpa only [S, Finset.sum_mul] using
          (integrable_finset_sum (Finset.range k) (fun i _ => hProd i k))
      have hzero : (∫ ω, S k ω * X k ω ∂P) = 0 := by
        simp only [S, Finset.sum_mul]
        rw [integral_finset_sum _ (fun i _ => hProd i k)]
        exact Finset.sum_eq_zero fun i hi => hOrth i k (Finset.mem_range.mp hi)
      have hSInt := (hSq _ (hS k) (mul_nonneg (Nat.cast_nonneg k) hC) (hSB k)).1
      have hXInt := hSq _ (hX k) hC (hBound k)
      have hEq : (fun ω => S (k + 1) ω ^ 2) =
          (fun ω => (S k ω ^ 2 + X k ω ^ 2) + 2 * (S k ω * X k ω)) := by
        funext ω
        simp only [S, Finset.sum_range_succ]
        ring
      have hSquares : Integrable (fun ω => S k ω ^ 2 + X k ω ^ 2) P := hSInt.add hXInt.1
      rw [hEq, integral_add hSquares (hSX.const_mul 2), integral_add hSInt hXInt.1,
        integral_const_mul, hzero, mul_zero, add_zero, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih hXInt.2
  have hSInt := (hSq _ (hS n) (mul_nonneg (Nat.cast_nonneg n) hC) (hSB n)).1
  have hPInt := hSq R hp hC hPartial
  have hBoth : ∀ᵐ ω ∂P, |S n ω + R ω| ≤ n * C + C := by
    filter_upwards [hSB n, hPartial] with ω hω hω'
    exact (abs_add_le _ _).trans (add_le_add hω hω')
  have hi := (hSq _ ((hS n).add hp) (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hC) hC) hBoth).1
  refine ⟨hi, ?_⟩
  change (∫ ω, (S n ω + R ω) ^ 2 ∂P) ≤ _
  calc
    _ ≤ ∫ ω, 2 * (S n ω ^ 2 + R ω ^ 2) ∂P :=
      integral_mono hi ((hSInt.add hPInt.1).const_mul 2) (fun ω => by nlinarith [sq_nonneg (S n ω - R ω)])
    _ = 2 * ((∫ ω, S n ω ^ 2 ∂P) + ∫ ω, R ω ^ 2 ∂P) := by
      rw [integral_const_mul, integral_add hSInt hPInt.1]
    _ ≤ 2 * (n + 1) * C ^ 2 := by
      rw [mul_assoc, add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (hS2 n) hPInt.2) (by norm_num)

end SBM
