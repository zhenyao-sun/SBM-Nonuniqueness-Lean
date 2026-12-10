import SBM.SelectionGoodInitialEvent
import Mathlib.Algebra.Order.Field.GeomSum

open MeasureTheory Set Finset
open scoped BigOperators

namespace SBM.SelectionInitialScreens

open SBM.SelectionSourceTruncation

/-- The finite prefix screen statistic used at the end of a proposal
interval. -/
noncomputable def prefixScreen (N : ℕ) (B : ℕ → ℝ) : ℝ :=
  (range (N + 1)).sup' nonempty_range_add_one fun k =>
    (∑ j ∈ range (k + 1), B j) / ((k : ℝ) + 1)

theorem prefixScreen_le_iff (N : ℕ) (B : ℕ → ℝ) (a : ℝ) :
    prefixScreen N B ≤ a ↔ ∀ k ≤ N, (∑ j ∈ range (k + 1), B j) ≤ a * ((k : ℝ) + 1) := by
  rw [prefixScreen, Finset.sup'_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  exact forall_congr' fun k => forall_congr' fun _ =>
    div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)

/-- Replacing each cascade increment by its weighted absolute sum
controls every prefix simultaneously. -/
theorem prefixScreen_le_error (N : ℕ) {B B' E : ℕ → ℝ} {C : ℝ}
    (hB : ∀ k ≤ N, (∑ j ∈ range (k + 1), B j) ≤ C * ((k : ℝ) + 1))
    (hE : ∀ j ≤ N, B' j ≤ B j + |E j|) :
    prefixScreen N B' ≤ C + ∑ j ∈ range (N + 1), |E j| / ((j : ℝ) + 1) := by
  rw [prefixScreen_le_iff]
  intro k hk
  have hnum (j : ℕ) (hj : j ∈ range (k + 1)) : |E j| ≤
      ((k : ℝ) + 1) * (|E j| / ((j : ℝ) + 1)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [mul_comm ((k : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  calc
    _ ≤ ∑ j ∈ range (k + 1), (B j + |E j|) :=
      sum_le_sum fun j hj => hE j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk)
    _ ≤ C * ((k : ℝ) + 1) + ∑ j ∈ range (k + 1),
        ((k : ℝ) + 1) * (|E j| / ((j : ℝ) + 1)) := by
      rw [sum_add_distrib]
      exact add_le_add (hB k hk) (sum_le_sum hnum)
    _ ≤ _ := by
      rw [← mul_sum, mul_comm ((k : ℝ) + 1), add_mul]
      refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) _
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
        (fun _ _ _ => by positivity)

/-- The dyadic variance ratio is the square of the geometric discount
used in the fluctuation estimate. -/
theorem dyadic_screen_ratio {N j : ℕ} (hj : j ≤ N) :
    ((2 : ℝ)⁻¹) ^ N / ((2 : ℝ)⁻¹) ^ j = (((Real.sqrt 2)⁻¹) ^ (N - j)) ^ 2 := by
  have hh : (((Real.sqrt 2)⁻¹) ^ (N - j)) ^ 2 = ((2 : ℝ)⁻¹) ^ (N - j) := by
    rw [← pow_mul, mul_comm (N - j), pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hh, show ((2 : ℝ)⁻¹) ^ N =
    ((2 : ℝ)⁻¹) ^ (N - j) * ((2 : ℝ)⁻¹) ^ j by rw [← pow_add, Nat.sub_add_cancel hj]]
  exact mul_div_cancel_right₀ _ (by positivity)

/-- From the isometry bounds for all prefix noise terms, the expected
weighted error is uniform in the number of dyadic scales. -/
theorem expected_prefix_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (E : ℕ → Ω → ℝ)
    (hE : ∀ j ≤ N, MemLp (E j) 2 μ)
    (hvar : ∀ j ≤ N, (∫ ω, E j ω ^ 2 ∂μ) ≤
      (((2 : ℝ)⁻¹) ^ N / ((2 : ℝ)⁻¹) ^ j) * (C * ((j : ℝ) + 1))) :
    Integrable (fun ω => ∑ j ∈ range (N + 1), |E j ω| / ((j : ℝ) + 1)) μ ∧
      (∫ ω, (∑ j ∈ range (N + 1), |E j ω| / ((j : ℝ) + 1)) ∂μ) ≤
        Real.sqrt C / (1 - (Real.sqrt 2)⁻¹) := by
  let q := (Real.sqrt 2)⁻¹
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < 1 := by
    dsimp [q]
    have h : (1 : ℝ) < Real.sqrt 2 := by
      simpa only [Real.sqrt_one] using
        (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2))
    exact inv_lt_one_of_one_lt₀ h
  have hInt (j : ℕ) (hj : j ∈ range (N + 1)) :
      Integrable (fun ω => |E j ω| / ((j : ℝ) + 1)) μ :=
    (((hE j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).integrable one_le_two).abs).div_const _
  refine ⟨integrable_finset_sum _ hInt, ?_⟩
  rw [integral_finset_sum _ hInt]
  have hterm (j : ℕ) (hj : j ∈ range (N + 1)) :
      (∫ ω, |E j ω| / ((j : ℝ) + 1) ∂μ) ≤ Real.sqrt C * q ^ (N - j) := by
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hs : 0 < (j : ℝ) + 1 := by positivity
    have hnorm := (hE j hj').norm
    have hcs := integral_event_le_sqrt_moment hnorm (ae_of_all _ fun _ => norm_nonneg _)
      (bad := univ) MeasurableSet.univ
    simp only [Real.norm_eq_abs, setIntegral_univ, measureReal_univ_eq_one, Real.sqrt_one, mul_one, sq_abs] at hcs
    have hv := hvar j hj'
    rw [dyadic_screen_ratio hj'] at hv
    have hv' : (∫ ω, E j ω ^ 2 ∂μ) ≤ (q ^ (N - j) * Real.sqrt C * ((j : ℝ) + 1)) ^ 2 := by
      calc
        _ ≤ (q ^ (N - j)) ^ 2 * (C * ((j : ℝ) + 1)) := hv
        _ ≤ (q ^ (N - j)) ^ 2 * (C * ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (by nlinarith only [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]) hC) (sq_nonneg _)
        _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
    have h := hcs.trans (Real.sqrt_le_sqrt hv')
    rw [Real.sqrt_sq (by positivity : 0 ≤ q ^ (N - j) * Real.sqrt C * ((j : ℝ) + 1))] at h
    rw [integral_div]
    apply (div_le_iff₀ hs).2
    simpa only [mul_comm (Real.sqrt C) (q ^ (N - j))] using h
  calc
    _ ≤ ∑ j ∈ range (N + 1), Real.sqrt C * q ^ (N - j) := sum_le_sum hterm
    _ = Real.sqrt C * ∑ j ∈ range (N + 1), q ^ j := by
      rw [← mul_sum]
      congr 1
      simpa only [Nat.add_sub_cancel] using (sum_range_reflect (fun j => q ^ j) (N + 1))
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [← Nat.Ico_zero_eq_range, ← one_div]
      simpa only [pow_zero] using
        (geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1) hq₀ hq)

/-- Transfer the prefix statistic through a bounded density. The
density identity is used only for this nonnegative statistic. -/
theorem prefixScreen_after_density {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} {f ρ : Ω → ℝ} {Y : Ω' → ℝ}
    (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) (hρ : ∀ᵐ ω ∂μ, 0 ≤ ρ ω ∧ ρ ω ≤ 3 / 2)
    (hchange : (∫ ω, Y ω ∂ν) = ∫ ω, ρ ω * f ω ∂μ)
    {U : ℝ} (hU : (∫ ω, f ω ∂μ) ≤ U) :
    (∫ ω, Y ω ∂ν) ≤ (3 / 2) * U := by
  rw [hchange]
  refine (integral_mono_of_nonneg ?_ (hf.const_mul (3 / 2)) ?_).trans ?_
  · filter_upwards [hρ, hf₀] with _ hρ' hf'; exact mul_nonneg hρ'.1 hf'
  · filter_upwards [hρ, hf₀] with _ hρ' hf'; exact mul_le_mul_of_nonneg_right hρ'.2 hf'
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hU (by norm_num)

/-- From the screened initial prefixes, the individual isometry
bounds and the pathwise backward-test inequalities, the terminal
prefix statistic has a uniform first moment under the unperturbed law. -/
theorem expected_terminal_prefix_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (B : ℕ → ℝ) (B' E : ℕ → Ω → ℝ)
    (hB₀ : ∀ j, 0 ≤ B j)
    (hB : ∀ k ≤ N, (∑ j ∈ range (k + 1), B j) ≤ C * ((k : ℝ) + 1))
    (hE : ∀ j ≤ N, MemLp (E j) 2 μ)
    (hvar : ∀ j ≤ N, (∫ ω, E j ω ^ 2 ∂μ) ≤
      (((2 : ℝ)⁻¹) ^ N / ((2 : ℝ)⁻¹) ^ j) * B j)
    (hpost : ∀ᵐ ω ∂μ, ∀ j ≤ N, B' j ω ≤ B j + |E j ω|)
    (hfm : Measurable (fun ω => prefixScreen N (fun j => B' j ω)))
    (hf₀ : ∀ᵐ ω ∂μ, 0 ≤ prefixScreen N (fun j => B' j ω)) :
    Integrable (fun ω => prefixScreen N (fun j => B' j ω)) μ ∧
      (∫ ω, prefixScreen N (fun j => B' j ω) ∂μ) ≤
        C + Real.sqrt C / (1 - (Real.sqrt 2)⁻¹) := by
  have hBsingle (j : ℕ) (hj : j ≤ N) : B j ≤ C * ((j : ℝ) + 1) :=
    (single_le_sum (s := range (j + 1)) (fun i _ => hB₀ i)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (hB j hj)
  have he := expected_prefix_error_le N hC E hE (fun j hj =>
    (hvar j hj).trans (mul_le_mul_of_nonneg_left (hBsingle j hj) (by positivity)))
  have hdom := hpost.mono fun _ hω => prefixScreen_le_error N hB hω
  have hi := (integrable_const C).add he.1
  have hf : Integrable (fun ω => prefixScreen N (fun j => B' j ω)) μ :=
    hi.mono' hfm.aestronglyMeasurable (by
      filter_upwards [hf₀, hdom] with ω hn hd
      rw [Real.norm_of_nonneg hn]
      exact hd)
  refine ⟨hf, (integral_mono_ae hf hi hdom).trans ?_⟩
  have heq : (∫ ω, C + ∑ j ∈ range (N + 1), |E j ω| / ((j : ℝ) + 1) ∂μ) =
      (∫ _ω, C ∂μ) + ∫ ω, (∑ j ∈ range (N + 1), |E j ω| / ((j : ℝ) + 1)) ∂μ :=
    integral_add (integrable_const C) he.1
  change (∫ ω, C + (∑ j ∈ range (N + 1), |E j ω| / ((j : ℝ) + 1)) ∂μ) ≤ _
  rw [heq]
  simpa using add_le_add_left he.2 C

end SBM.SelectionInitialScreens
