import SBM.DyadicPrefixCovariance
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

private theorem exists_power_two_cover (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * n := by
  have hex : ∃ k : ℕ, n ≤ 2 ^ k := ⟨n, Nat.lt_two_pow_self.le⟩
  cases hk : Nat.find hex with
  | zero => exact ⟨0, hk ▸ Nat.find_spec hex, by simp; omega⟩
  | succ k =>
    refine ⟨k + 1, hk ▸ Nat.find_spec hex, ?_⟩
    have hlt : 2 ^ k < n := by
      by_contra! he
      exact (Nat.find_min hex (hk.symm ▸ Nat.lt_succ_self k)) he
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 hlt.le

/-- A finite sequence of nonnegative observations with a linear
deterministic prefix envelope and second-moment error (O(n)) has all
prefix means bounded outside one event of probability (2C/A^2). -/
theorem dyadic_prefix_bad_probability
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (N : ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (hX : ∀ j < N, Measurable (X j))
    (hX₀ : ∀ j < N, 0 ≤ᵐ[Q] X j)
    {B C A : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 < A)
    (hZi : ∀ n ≤ N, Integrable (fun ω => Z n ω ^ 2) Q)
    (hMom : ∀ n ≤ N, (∫ ω, Z n ω ^ 2 ∂Q) ≤ C * n)
    (hBound : ∀ n ≤ N, ∀ᵐ ω ∂Q, (∑ j ∈ Finset.range n, X j ω) ≤ B * n + Z n ω) :
    Q {ω | ∃ n : ℕ, n ≤ N ∧ 2 * (B + A) * n < ∑ j ∈ Finset.range n, X j ω} ≤
      ENNReal.ofReal (2 * C / A ^ 2) := by
  let S (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range n, X j ω
  let E (k : ℕ) := {ω | (B + A) * (2 : ℝ) ^ k < S (min N (2 ^ k)) ω}
  have hS (n : ℕ) (hn : n ≤ N) : Measurable (S n) :=
    Finset.measurable_sum _ fun j hj => hX j ((Finset.mem_range.mp hj).trans_le hn)
  have hXall : ∀ᵐ ω ∂Q, ∀ j < N, 0 ≤ X j ω := by
    rw [ae_all_iff]
    exact fun j => by
      by_cases hj : j < N
      · exact (hX₀ j hj).mono fun _ he _ => he
      · exact ae_of_all _ fun _ h => (hj h).elim
  let D := C / A ^ 2
  have hD : 0 ≤ D := div_nonneg hC (sq_nonneg _)
  have hE (k : ℕ) : Q (E k) ≤ ENNReal.ofReal (D * (1 / 2 : ℝ) ^ k) := by
    let n := min N (2 ^ k)
    let τ := (A * (2 : ℝ) ^ k) ^ 2
    have hn : n ≤ N := min_le_left _ _
    have hn' : (n : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (min_le_right N (2 ^ k))
    have ht : 0 < τ := by dsimp only [τ]; positivity
    have he : ∀ᵐ ω ∂Q, ω ∈ E k → ω ∈ {ω | τ ≤ Z n ω ^ 2} := by
      filter_upwards [hBound n hn] with ω hb hω
      change (B + A) * (2 : ℝ) ^ k < S n ω at hω
      have he : A * (2 : ℝ) ^ k ≤ Z n ω := by
        linarith [mul_le_mul_of_nonneg_left hn' hB]
      exact pow_le_pow_left₀ (by positivity) he 2
    have hMe := measure_mono_ae he
    have hMk := mul_meas_ge_le_integral_of_nonneg (μ := Q)
      (ae_of_all _ fun ω => sq_nonneg (Z n ω)) (hZi n hn) τ
    refine hMe.trans ?_
    have hm : Q.real {ω | τ ≤ Z n ω ^ 2} ≤ D * (1 / 2 : ℝ) ^ k := by
      have hh : Q.real {ω | τ ≤ Z n ω ^ 2} ≤ (∫ ω, Z n ω ^ 2 ∂Q) / τ := by
        apply (le_div_iff₀ ht).mpr
        rw [mul_comm]
        exact hMk
      refine (hh.trans (div_le_div_of_nonneg_right
        ((hMom n hn).trans (mul_le_mul_of_nonneg_left hn' hC)) ht.le)).trans_eq ?_
      dsimp only [D, τ]
      rw [div_pow, one_pow, mul_pow]
      have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    exact (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm ▸ ENNReal.ofReal_le_ofReal hm
  let Bad := {ω | ∃ n : ℕ, n ≤ N ∧ 2 * (B + A) * n < S n ω}
  have hSub : Bad ≤ᵐ[Q] ⋃ k, E k := by
    filter_upwards [hXall] with ω hx
    intro hω
    obtain ⟨n, hn, hfail⟩ := hω
    have hn₀ : 0 < n := by
      by_contra! he
      have hzero : n = 0 := by omega
      simp [hzero, S] at hfail
    obtain ⟨k, hk, hk'⟩ := exists_power_two_cover n hn₀
    have hk'' : (2 : ℝ) ^ k ≤ 2 * n := by exact_mod_cast hk'
    have hSn : S n ω ≤ S (min N (2 ^ k)) ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_min hn hk))
        (fun j hj _ => hx j ((Finset.mem_range.mp hj).trans_le (min_le_left ..)))
    refine mem_iUnion.mpr ⟨k, ?_⟩
    change (B + A) * (2 : ℝ) ^ k < _
    exact ((mul_le_mul_of_nonneg_left hk'' (add_nonneg hB hA.le)).trans_eq (by ring)).trans_lt
      (hfail.trans_le hSn)
  have hSeries : Summable (fun k : ℕ => D * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left D
  calc
    Q Bad ≤ Q (⋃ k, E k) := measure_mono_ae hSub
    _ ≤ ∑' k, Q (E k) := measure_iUnion_le E
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (D * (1 / 2 : ℝ) ^ k) := ENNReal.tsum_le_tsum hE
    _ = ENNReal.ofReal (2 * C / A ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hSeries, tsum_mul_left,
        tsum_geometric_two]
      congr 1
      unfold D
      ring

end SBM
