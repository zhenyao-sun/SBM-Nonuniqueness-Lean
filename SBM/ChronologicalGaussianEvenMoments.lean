import SBM.GaussianPolynomialMoments
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SBM

private theorem centeredMoment_odd (v : ℝ) (k : ℕ) :
    centeredGaussianMoment v (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, centeredGaussianMoment, ih, mul_zero]

private theorem centeredMoment_even (v : ℝ) (k : ℕ) :
    centeredGaussianMoment v (2 * k) = centeredGaussianMoment 1 (2 * k) * v ^ k := by
  induction k with
  | zero => simp [centeredGaussianMoment]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, centeredGaussianMoment,
      centeredGaussianMoment, ih, pow_succ]
    ring

private theorem centeredMoment_one_nonneg (k : ℕ) :
    0 ≤ centeredGaussianMoment 1 k := by
  induction k using Nat.caseStrongRecOn with
  | zero => simp [centeredGaussianMoment]
  | ind k ih =>
    cases k with
    | zero => simp [centeredGaussianMoment]
    | succ k =>
      rw [centeredGaussianMoment, mul_one]
      exact mul_nonneg (by positivity) (ih k (Nat.le_succ k))

private def gaussianEvenCoefficient (m j : ℕ) : ℝ :=
  (Nat.choose (2 * m) (2 * j) : ℝ) * centeredGaussianMoment 1 (2 * (m - j))

private theorem gaussianEvenCoefficient_nonneg (m j : ℕ) :
    0 ≤ gaussianEvenCoefficient m j :=
  mul_nonneg (Nat.cast_nonneg _) (centeredMoment_one_nonneg _)

/-- Exact conditional polynomial in the squared incoming state and the
variance for moment order `2 * m`. -/
def gaussianEvenPolynomial (m : ℕ) (a v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), gaussianEvenCoefficient m j * (a ^ j * v ^ (m - j))

/-- A partition-independent one-step constant for the squared even-order norm. -/
def gaussianEvenStepConstant (m : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m + 1), gaussianEvenCoefficient m j

theorem one_le_gaussianEvenStepConstant (m : ℕ) : 1 ≤ gaussianEvenStepConstant m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ gaussianEvenCoefficient_nonneg m j)

theorem integral_gaussianReal_shift_even (a : ℝ) (v : ℝ≥0) (m : ℕ) :
    (∫ z, (a + z) ^ (2 * m) ∂gaussianReal 0 v) =
      gaussianEvenPolynomial m (a ^ 2) v := by
  classical
  rw [integral_gaussianReal_shift_pow, gaussianEvenPolynomial]
  let s := Finset.range (m + 1)
  let e : ℕ ↪ ℕ := ⟨fun j ↦ 2 * j, fun i j h ↦ by change 2 * i = 2 * j at h; omega⟩
  have he : s.map e ⊆ Finset.range (2 * m + 1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hi' := Finset.mem_range.mp hi
    apply Finset.mem_range.mpr
    change 2 * i < 2 * m + 1
    omega
  rw [← Finset.sum_subset he]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j hj
    change a ^ (2 * j) * centeredGaussianMoment (v : ℝ) (2 * m - 2 * j) *
      ↑((2 * m).choose (2 * j)) = _
    rw [← Nat.mul_sub, centeredMoment_even, pow_mul]
    unfold gaussianEvenCoefficient
    ring
  · intro j hj hj'
    have hle : j ≤ 2 * m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hOdd : ∃ k, 2 * m - j = 2 * k + 1 := by
      by_contra nh
      apply hj'
      refine Finset.mem_map.mpr ⟨j / 2, Finset.mem_range.mpr (by dsimp [s] at *; omega), ?_⟩
      change 2 * (j / 2) = j
      by_contra h
      apply nh
      exact ⟨(2 * m - j) / 2, by omega⟩
    obtain ⟨k, hk⟩ := hOdd
    rw [hk, centeredMoment_odd, mul_zero, zero_mul]

private theorem gaussianEvenPolynomial_le (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gaussianEvenPolynomial m a b ≤ (a + gaussianEvenStepConstant m * b) ^ m := by
  classical
  rw [gaussianEvenPolynomial, add_pow]
  apply Finset.sum_le_sum
  intro j hj
  let C := gaussianEvenStepConstant m
  have hC : 1 ≤ C := one_le_gaussianEvenStepConstant m
  have hjm := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hc : gaussianEvenCoefficient m j ≤ C ^ (m - j) * (m.choose j : ℝ) := by
    by_cases he : j = m
    · subst j
      simp [gaussianEvenCoefficient, centeredGaussianMoment]
    · have hj₁ : 1 ≤ m - j := by omega
      have hcC : gaussianEvenCoefficient m j ≤ C :=
        (Finset.single_le_sum (fun j _ ↦ gaussianEvenCoefficient_nonneg m j) hj).trans
          (le_add_of_nonneg_left zero_le_one)
      refine hcC.trans ((show C ≤ C ^ (m - j) from ?_).trans ?_)
      · simpa only [pow_one] using pow_le_pow_right₀ hC hj₁
      · apply le_mul_of_one_le_right (by positivity)
        exact_mod_cast Nat.choose_pos hjm
  rw [mul_pow]
  calc
    _ ≤ C ^ (m - j) * (m.choose j : ℝ) * (a ^ j * b ^ (m - j)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem nonneg_pow_memLp {u : Ω → ℝ} (hu : AEStronglyMeasurable u P)
    (hu₀ : ∀ ω, 0 ≤ u ω) {m k : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hi : Integrable (fun ω ↦ u ω ^ m) P) :
    MemLp (fun ω ↦ u ω ^ k) (ENNReal.ofReal ((m : ℝ) / k)) P := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 < (m : ℝ) / k := div_pos hm' hk'
  have he (ω : Ω) : ‖u ω ^ k‖ ^ (ENNReal.ofReal ((m : ℝ) / k)).toReal = u ω ^ m := by
    rw [Real.norm_of_nonneg (pow_nonneg (hu₀ ω) _), ENNReal.toReal_ofReal hq.le,
      ← Real.rpow_natCast_mul (hu₀ ω), show (k : ℝ) * ((m : ℝ) / k) = m by field_simp,
      Real.rpow_natCast]
  apply (integrable_norm_rpow_iff ((continuous_id.pow k).comp_aestronglyMeasurable hu)
    (by simp [hq]) ENNReal.ofReal_ne_top).mp
  simpa only [id_eq, he] using hi

private theorem root_pow {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 0 < m) :
    (a ^ (1 / (m : ℝ))) ^ m = a := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Real.rpow_mul_natCast ha, div_mul_cancel₀ _ hm', Real.rpow_one]

private theorem mixed_moment_le {f v : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hv : AEStronglyMeasurable v P) (hf₀ : ∀ ω, 0 ≤ f ω) (hv₀ : ∀ ω, 0 ≤ v ω)
    {m : ℕ} (hm : 0 < m) (hfi : Integrable (fun ω ↦ f ω ^ m) P)
    (hvi : Integrable (fun ω ↦ v ω ^ m) P) (j : ℕ) (hj : j ≤ m) :
    Integrable (fun ω ↦ f ω ^ j * v ω ^ (m - j)) P ∧
      (∫ ω, f ω ^ j * v ω ^ (m - j) ∂P) ≤
        (((∫ ω, f ω ^ m ∂P) ^ (1 / (m : ℝ))) ^ j *
          ((∫ ω, v ω ^ m ∂P) ^ (1 / (m : ℝ))) ^ (m - j)) := by
  have hF := integral_nonneg (μ := P) (fun ω ↦ pow_nonneg (hf₀ ω) m)
  have hV := integral_nonneg (μ := P) (fun ω ↦ pow_nonneg (hv₀ ω) m)
  by_cases hj₀ : j = 0
  · subst j
    simpa only [pow_zero, one_mul, Nat.sub_zero, root_pow hV hm] using
      (show Integrable (fun ω ↦ v ω ^ m) P ∧ _ ≤ _ from ⟨hvi, le_rfl⟩)
  by_cases hjm : j = m
  · subst j
    simpa only [Nat.sub_self, pow_zero, mul_one, root_pow hF hm] using
      (show Integrable (fun ω ↦ f ω ^ m) P ∧ _ ≤ _ from ⟨hfi, le_rfl⟩)
  let l := m - j
  have hj' : (0 : ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero hj₀)
  have hl : 0 < l := Nat.sub_pos_of_lt (lt_of_le_of_ne hj hjm)
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hjl : (j : ℝ) + l = m := by exact_mod_cast (show j + l = m by omega)
  have hconj : ((m : ℝ) / j).HolderConjugate ((m : ℝ) / l) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hj').mpr (by linarith), ?_⟩
    rw [inv_div, inv_div, ← add_div, hjl, div_self (by linarith)]
  have hfp := nonneg_pow_memLp hf hf₀ (Nat.pos_of_ne_zero hj₀) hm hfi
  have hvp := nonneg_pow_memLp hv hv₀ hl hm hvi
  letI : ENNReal.HolderTriple (ENNReal.ofReal ((m : ℝ) / j)) (ENNReal.ofReal ((m : ℝ) / l)) 1 :=
    hconj.ennrealOfReal
  refine ⟨memLp_one_iff_integrable.mp (hvp.smul hfp), ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all P fun ω ↦ pow_nonneg (hf₀ ω) j)
    (ae_of_all P fun ω ↦ pow_nonneg (hv₀ ω) l) hfp hvp
  have hp (z : ℝ) (hz : 0 ≤ z) (k : ℕ) (hk : (k : ℝ) ≠ 0) :
      (z ^ k) ^ ((m : ℝ) / k) = z ^ m := by
    rw [← Real.rpow_natCast_mul hz, show (k : ℝ) * ((m : ℝ) / k) = m by field_simp,
      Real.rpow_natCast]
  simp_rw [hp _ (hf₀ _) j hj'.ne', hp _ (hv₀ _) l hl'.ne'] at h
  have hr (z : ℝ) (hz : 0 ≤ z) (k : ℕ) (hk : (k : ℝ) ≠ 0) :
      z ^ (1 / ((m : ℝ) / k)) = (z ^ (1 / (m : ℝ))) ^ k := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [← Real.rpow_mul_natCast hz]
    congr 1
    field_simp
  rw [hr _ hF j hj'.ne', hr _ hV l hl'.ne'] at h
  exact h

/-- Hölder applied to the exact polynomial gives a linear bound in the
variance norm for the square of each even-order norm. -/
theorem gaussianEvenPolynomial_integral_root_le {m : ℕ} (hm : 0 < m) {f v : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hv : AEStronglyMeasurable v P)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hv₀ : ∀ ω, 0 ≤ v ω)
    (hfi : Integrable (fun ω ↦ f ω ^ m) P) (hvi : Integrable (fun ω ↦ v ω ^ m) P) :
    (∫ ω, gaussianEvenPolynomial m (f ω) (v ω) ∂P) ^ (1 / (m : ℝ)) ≤
      (∫ ω, f ω ^ m ∂P) ^ (1 / (m : ℝ)) +
        gaussianEvenStepConstant m * (∫ ω, v ω ^ m ∂P) ^ (1 / (m : ℝ)) := by
  let A := (∫ ω, f ω ^ m ∂P) ^ (1 / (m : ℝ))
  let B := (∫ ω, v ω ^ m ∂P) ^ (1 / (m : ℝ))
  have hA : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun ω ↦ pow_nonneg (hf₀ ω) _) _
  have hB : 0 ≤ B := Real.rpow_nonneg (integral_nonneg fun ω ↦ pow_nonneg (hv₀ ω) _) _
  have hC := zero_le_one.trans (one_le_gaussianEvenStepConstant m)
  have hInt : (∫ ω, gaussianEvenPolynomial m (f ω) (v ω) ∂P) ≤ gaussianEvenPolynomial m A B := by
    unfold gaussianEvenPolynomial
    rw [integral_finset_sum]
    · apply Finset.sum_le_sum
      intro j hj
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (mixed_moment_le hf hv hf₀ hv₀ hm hfi hvi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2
        (gaussianEvenCoefficient_nonneg m j)
    · intro j hj
      exact (mixed_moment_le hf hv hf₀ hv₀ hm hfi hvi j
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1.const_mul _
  have h₀ : 0 ≤ ∫ ω, gaussianEvenPolynomial m (f ω) (v ω) ∂P := by
    exact integral_nonneg fun ω ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (gaussianEvenCoefficient_nonneg m j) (mul_nonneg (pow_nonneg (hf₀ ω) _) (pow_nonneg (hv₀ ω) _))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (Real.rpow_le_rpow h₀ (hInt.trans (gaussianEvenPolynomial_le m hA hB))
    (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast_mul (show 0 ≤ A + gaussianEvenStepConstant m * B by positivity),
    mul_div_cancel₀ _ hm'.ne', Real.rpow_one]

end SBM
