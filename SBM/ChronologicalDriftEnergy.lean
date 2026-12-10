import SBM.ShiftedWalshFiniteSum
import SBM.RegularizedLikelihoodMild

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Only the current entry contributes to a sum of time-supported
entries at a point in a chronological slot. -/
theorem chronological_sum_on_slot (clock : ℕ → ℝ) (hc : Monotone clock)
    (a : ℕ → ℝ) (n : ℕ) {r : ℝ}
    (hsupp : ∀ i < n, r ∉ Ioc (clock i) (clock (i + 1)) → a i = 0)
    {i : ℕ} (hin : i < n) (hi : r ∈ Ioc (clock i) (clock (i + 1))) :
    (∑ j ∈ Finset.range n, a j) = a i := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hin)
  intro j hj hji
  apply hsupp j (Finset.mem_range.mp hj)
  intro hjz
  rcases lt_or_gt_of_ne hji with h | h
  · exact (not_lt_of_ge (hjz.2.trans (hc h))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (hc h))) hjz.1

omit [IsProbabilityMeasure P] in
/-- Only the drift from the current slot contributes in its interior. -/
theorem PredictableL2.chronological_val_on_slot (clock : ℕ → ℝ) (hc : Monotone clock)
    (k : ℕ → PredictableL2 F) (n : ℕ)
    (hsupp : ∀ i < n, ∀ z, z.2.1 ∉ Ioc (clock i) (clock (i + 1)) → (k i).val z = 0)
    {i : ℕ} (hin : i < n) (z : Ω × SpaceTime) (hi : z.2.1 ∈ Ioc (clock i) (clock (i + 1))) :
    ((PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) k).val z) = (k i).val z := by
  change (∑ j ∈ Finset.range n, (1 : ℝ) * (k j).val z) = _
  simp only [one_mul]
  exact chronological_sum_on_slot clock hc (fun j => (k j).val z) n
    (fun j hj => hsupp j hj z) hin hi

/-- Disjoint time supports make the samplewise drift energy add
exactly across the chronological intervals. -/
theorem PredictableL2.chronological_rowEnergy (clock : ℕ → ℝ) (hc : Monotone clock)
    (k : ℕ → PredictableL2 F) (n : ℕ)
    (hsupp : ∀ i < n, ∀ z, z.2.1 ∉ Ioc (clock i) (clock (i + 1)) → (k i).val z = 0) :
    let K := PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) k
    ∀ᵐ ω ∂P, (∫ p, K.val (ω, p) ^ 2 ∂intensity) =
      ∑ i ∈ Finset.range n, ∫ p, (k i).val (ω, p) ^ 2 ∂intensity := by
  classical
  intro K
  have hi (i : ℕ) : ∀ᵐ ω ∂P, Integrable (fun p => (k i).val (ω, p) ^ 2) intensity :=
    (k i).squareIntegrable.integrable_sq.prod_right_ae
  have hpoint (z : Ω × SpaceTime) :
      K.val z ^ 2 = ∑ i ∈ Finset.range n, (k i).val z ^ 2 := by
    change (∑ i ∈ Finset.range n, (1 : ℝ) * (k i).val z) ^ 2 = _
    simp only [one_mul]
    by_cases h : ∃ i < n, z.2.1 ∈ Ioc (clock i) (clock (i + 1))
    · obtain ⟨i, hin, hi⟩ := h
      have hzero (j : ℕ) (hjn : j ∈ Finset.range n) (hji : j ≠ i) : (k j).val z = 0 := by
        apply hsupp j (Finset.mem_range.mp hjn) z
        intro hj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact (not_lt_of_ge (hj.2.trans (hc hlt))) hi.1
        · exact (not_lt_of_ge (hi.2.trans (hc hgt))) hj.1
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hin) hzero,
        Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hin) (fun j hj hji => by
          rw [hzero j hj hji, zero_pow (by decide)])]
    · have hzero (j : ℕ) (hj : j ∈ Finset.range n) : (k j).val z = 0 :=
        hsupp j (Finset.mem_range.mp hj) z fun hp => h ⟨j, Finset.mem_range.mp hj, hp⟩
      simp only [Finset.sum_eq_zero hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      symm
      exact Finset.sum_eq_zero fun j hj => by rw [hzero j hj, zero_pow (by decide)]
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  simp_rw [hpoint]
  exact integral_finset_sum _ fun j _ => hω j

/-- Finite disjoint drifts with bounded row energies provide a bounded
row energy for the full fixed-sign shift. -/
theorem PredictableL2.chronological_rowEnergy_bound (clock : ℕ → ℝ) (hc : Monotone clock)
    (k : ℕ → PredictableL2 F) (n : ℕ)
    (hsupp : ∀ i < n, ∀ z, z.2.1 ∉ Ioc (clock i) (clock (i + 1)) → (k i).val z = 0)
    (hC : ∀ i, ∃ C ≥ 0, ∀ᵐ ω ∂P, (∫ p, (k i).val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2) :
    let K := PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) k
    ∃ C ≥ 0, ∀ᵐ ω ∂P, (∫ p, K.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2 := by
  intro K
  choose C _ hCb using hC
  let R := ∑ i ∈ Finset.range n, C i ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt R, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [PredictableL2.chronological_rowEnergy clock hc k n hsupp, ae_all_iff.mpr hCb] with ω he hω
  rw [he, Real.sq_sqrt hR]
  exact Finset.sum_le_sum fun i _ => hω i

end SBM
