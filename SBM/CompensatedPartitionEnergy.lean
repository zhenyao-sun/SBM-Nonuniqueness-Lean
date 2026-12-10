import SBM.SelectionCenteredBracketMesh
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SBM

open SBM.SelectionCenteredBracketMesh

set_option maxHeartbeats 1300000 in
/-- Subtracting a drift whose squared increments vanish does not
change the limiting partition energy. For centered adapted
martingale increments this limit is the second moment of their sum. -/
theorem compensated_partition_energy
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (ℱ : ℕ → Filtration ℕ mΩ) (l : ℕ → ℕ)
    (Z A : ℕ → ℕ → Ω → ℝ) (V : Ω → ℝ)
    (hZm : ∀ n i, i < l n → StronglyMeasurable[ℱ n (i + 1)] (Z n i))
    (hZi : ∀ n i, i < l n → MemLp (Z n i) 2 Q)
    (hZc : ∀ n i, i < l n → Q[Z n i | ℱ n i] =ᵐ[Q] 0)
    (hSum : ∀ n, (fun ω => ∑ i ∈ Finset.range (l n), Z n i ω) =ᵐ[Q] V)
    (hAme : ∀ n i, i < l n → AEStronglyMeasurable (A n i) Q)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hDrift : ∀ n, ∀ᵐ ω ∂Q, (∑ i ∈ Finset.range (l n), A n i ω ^ 2) ≤ δ n)
    {b : ℝ} (hLimit : Tendsto
      (fun n => ∫ ω, (∑ i ∈ Finset.range (l n), (Z n i ω + A n i ω) ^ 2) ∂Q) atTop (𝓝 b)) :
    (∫ ω, V ω ^ 2 ∂Q) = b := by
  let S (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range (l n), Z n i ω ^ 2
  let H (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range (l n), (Z n i ω + A n i ω) ^ 2
  let C := ∫ ω, V ω ^ 2 ∂Q
  have hSi (n : ℕ) : Integrable (S n) Q := integrable_finset_sum _ fun i hi =>
    let h := hZi n i (Finset.mem_range.mp hi)
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have hAi (n i : ℕ) (hi : i < l n) : MemLp (A n i) 2 Q := by
    apply (memLp_two_iff_integrable_sq (hAme n i hi)).mpr
    refine (integrable_const (δ n)).mono' ((hAme n i hi).aemeasurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hDrift n] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (A n j ω)) (Finset.mem_range.mpr hi)).trans hω
  have hHi (n : ℕ) : Integrable (H n) Q := integrable_finset_sum _ fun i hi =>
    let h := (hZi n i (Finset.mem_range.mp hi)).add (hAi n i (Finset.mem_range.mp hi))
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have hE (n : ℕ) : (∫ ω, S n ω ∂Q) = C := by
    have hi := integral_finset_sum (Finset.range (l n)) (f := fun i ω => Z n i ω ^ 2)
      fun i hi => let h := hZi n i (Finset.mem_range.mp hi)
                  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
    change (∫ ω, ∑ i ∈ Finset.range (l n), Z n i ω ^ 2 ∂Q) = _
    rw [hi, ← integral_sq_sum_centered (ℱ n) (hZm n) (hZi n) (hZc n)]
    exact integral_congr_ae ((hSum n).mono fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
  have hS₀ (n : ℕ) (ω : Ω) : 0 ≤ S n ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC₀ : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hPt (n : ℕ) : ∀ᵐ ω ∂Q, |H n ω - S n ω| ≤ Real.sqrt (δ n) * (S n ω + 1) + δ n := by
    filter_upwards [hDrift n] with ω hω
    let K := ∑ i ∈ Finset.range (l n), A n i ω ^ 2
    let L := ∑ i ∈ Finset.range (l n), Z n i ω * A n i ω
    have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCS : L ^ 2 ≤ S n ω * K :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (l n)) (fun i => Z n i ω) (fun i => A n i ω)
    have hL : |L| ≤ Real.sqrt (S n ω) * Real.sqrt (δ n) := by
      have hsq : |L| ^ 2 ≤ (Real.sqrt (S n ω) * Real.sqrt (δ n)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (hS₀ n ω), Real.sq_sqrt (hδ n)]
        exact hCS.trans (mul_le_mul_of_nonneg_left hω (hS₀ n ω))
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hsq
    have he : H n ω - S n ω = 2 * L + K := by
      dsimp only [H, S, L, K]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hS : 2 * Real.sqrt (S n ω) ≤ S n ω + 1 := by
      nlinarith [Real.sq_sqrt (hS₀ n ω), sq_nonneg (Real.sqrt (S n ω) - 1)]
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hK]
    calc
      _ ≤ 2 * (Real.sqrt (S n ω) * Real.sqrt (δ n)) + δ n := by linarith [hL, hω]
      _ = Real.sqrt (δ n) * (2 * Real.sqrt (S n ω)) + δ n := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)) _
  have hAbs (n : ℕ) : |(∫ ω, H n ω ∂Q) - C| ≤ Real.sqrt (δ n) * (C + 1) + δ n := by
    have he := integral_sub (hHi n) (hSi n)
    rw [← hE n, ← he]
    refine (abs_integral_le_integral_abs.trans
      (integral_mono_ae ((hHi n).sub (hSi n)).abs ?_ (hPt n))).trans_eq ?_
    · exact (((hSi n).add (integrable_const _)).const_mul _).add (integrable_const _)
    · have hR := integral_add (((hSi n).add (integrable_const (1 : ℝ))).const_mul (Real.sqrt (δ n)))
        (integrable_const (δ n))
      simp only [Pi.add_apply] at hR
      rw [hR, integral_const_mul, integral_add (hSi n) (integrable_const _), hE n, integral_const,
        integral_const, measureReal_univ_eq_one, one_smul, one_smul]
  have hδ' : Tendsto (fun n => Real.sqrt (δ n) * (C + 1) + δ n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, zero_mul, zero_add] using
      (((Real.continuous_sqrt.tendsto 0).comp hδlim).mul_const (C + 1)).add hδlim
  have hLimC : Tendsto (fun n => ∫ ω, H n ω ∂Q) atTop (𝓝 C) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [Real.dist_eq] using hAbs n) hδ'
  exact tendsto_nhds_unique hLimC hLimit

end SBM
