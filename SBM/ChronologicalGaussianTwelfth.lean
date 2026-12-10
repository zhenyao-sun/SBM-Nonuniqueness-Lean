import SBM.GaussianPolynomialMoments
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory
open scoped BigOperators ENNReal

namespace SBM

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem real_pow_six_conjugate {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hi : Integrable (fun ω ↦ f ω ^ 6) P)
    (k : ℕ) (hk : 0 < k) :
    MemLp (fun ω ↦ f ω ^ k) (ENNReal.ofReal (6 / k)) P := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : (0 : ℝ) < 6 / k := by positivity
  have h (ω : Ω) : ‖f ω ^ k‖ ^ (ENNReal.ofReal (6 / k)).toReal = f ω ^ 6 := by
    rw [Real.norm_of_nonneg (pow_nonneg (hf₀ ω) _), ENNReal.toReal_ofReal hq.le,
      ← Real.rpow_natCast_mul (hf₀ ω), show (k : ℝ) * (6 / k) = 6 by field_simp]
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (f ω) 6
  apply (integrable_norm_rpow_iff ((continuous_id.pow k).comp_aestronglyMeasurable hf) (by simp [hq]) ENNReal.ofReal_ne_top).mp
  simpa only [id_eq, h] using hi

private theorem mixed_sixth {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P) (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω)
    (hfi : Integrable (fun ω ↦ f ω ^ 6) P) (hgi : Integrable (fun ω ↦ g ω ^ 6) P)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l = 6) :
    Integrable (fun ω ↦ f ω ^ k * g ω ^ l) P ∧
      (∫ ω, f ω ^ k * g ω ^ l ∂P) ≤
        ((∫ ω, f ω ^ 6 ∂P) ^ (1 / 6 : ℝ)) ^ k *
        ((∫ ω, g ω ^ 6 ∂P) ^ (1 / 6 : ℝ)) ^ l := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hkl' : (k : ℝ) + l = 6 := by exact_mod_cast hkl
  have hconj : (6 / (k : ℝ)).HolderConjugate (6 / (l : ℝ)) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hk').mpr (by linarith), ?_⟩
    rw [inv_div, inv_div, ← add_div, hkl']
    norm_num
  have hfp := real_pow_six_conjugate hf hf₀ hfi k hk
  have hgp := real_pow_six_conjugate hg hg₀ hgi l hl
  letI : ENNReal.HolderTriple (ENNReal.ofReal (6 / k)) (ENNReal.ofReal (6 / l)) 1 :=
    hconj.ennrealOfReal
  have hi := memLp_one_iff_integrable.mp (hgp.smul hfp)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all P fun ω ↦ pow_nonneg (hf₀ ω) k)
    (ae_of_all P fun ω ↦ pow_nonneg (hg₀ ω) l) hfp hgp
  have hpow (z : ℝ) (hz : 0 ≤ z) (j : ℕ) (hj : 0 < j) :
      (z ^ j) ^ (6 / (j : ℝ)) = z ^ (6 : ℕ) := by
    have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    rw [← Real.rpow_natCast_mul hz, show (j : ℝ) * (6 / j) = 6 by field_simp]
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast z 6
  simp_rw [hpow _ (hf₀ _) k hk, hpow _ (hg₀ _) l hl] at h
  have hroot (z : ℝ) (hz : 0 ≤ z) (j : ℕ) (hj : 0 < j) :
      z ^ (1 / (6 / (j : ℝ))) = (z ^ (1 / 6 : ℝ)) ^ j := by
    have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    rw [← Real.rpow_mul_natCast hz]
    congr 1
    field_simp
  rw [hroot _ (integral_nonneg fun ω ↦ pow_nonneg (hf₀ ω) 6) k hk,
    hroot _ (integral_nonneg fun ω ↦ pow_nonneg (hg₀ ω) 6) l hl] at h
  exact ⟨hi, h⟩

private theorem rpow_sixth_pow_six {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 6 : ℝ)) ^ 6 = a := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num

/-- Integrating the exact conditional Gaussian moment polynomial increases
the square of the (L^{12}) norm by at most eleven times the (L^6)
norm of the conditional variance. -/
theorem gaussianTwelfthPolynomial_integral_sixthRoot_le {f v : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hv : AEStronglyMeasurable v P)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hv₀ : ∀ ω, 0 ≤ v ω)
    (hfi : Integrable (fun ω ↦ f ω ^ 6) P) (hvi : Integrable (fun ω ↦ v ω ^ 6) P) :
    (∫ ω, gaussianTwelfthPolynomial (f ω) (v ω) ∂P) ^ (1 / 6 : ℝ) ≤
      (∫ ω, f ω ^ 6 ∂P) ^ (1 / 6 : ℝ) + 11 * (∫ ω, v ω ^ 6 ∂P) ^ (1 / 6 : ℝ) := by
  let a := (∫ ω, f ω ^ 6 ∂P) ^ (1 / 6 : ℝ)
  let b := (∫ ω, v ω ^ 6 ∂P) ^ (1 / 6 : ℝ)
  have hfa : 0 ≤ ∫ ω, f ω ^ 6 ∂P := integral_nonneg fun ω ↦ pow_nonneg (hf₀ ω) _
  have hvb : 0 ≤ ∫ ω, v ω ^ 6 ∂P := integral_nonneg fun ω ↦ pow_nonneg (hv₀ ω) _
  have ha : 0 ≤ a := Real.rpow_nonneg hfa _
  have hb : 0 ≤ b := Real.rpow_nonneg hvb _
  have h51 := mixed_sixth hf hv hf₀ hv₀ hfi hvi 5 1 (by decide) (by decide) rfl
  have h42 := mixed_sixth hf hv hf₀ hv₀ hfi hvi 4 2 (by decide) (by decide) rfl
  have h33 := mixed_sixth hf hv hf₀ hv₀ hfi hvi 3 3 (by decide) (by decide) rfl
  have h24 := mixed_sixth hf hv hf₀ hv₀ hfi hvi 2 4 (by decide) (by decide) rfl
  have h15 := mixed_sixth hf hv hf₀ hv₀ hfi hvi 1 5 (by decide) (by decide) rfl
  simp only [pow_one] at h51 h15
  have hi51 := h51.1.const_mul 66
  have hi42 := h42.1.const_mul 1485
  have hi33 := h33.1.const_mul 13860
  have hi24 := h24.1.const_mul 51975
  have hi15 := h15.1.const_mul 62370
  have hi06 := hvi.const_mul 10395
  have hInt : (∫ ω, gaussianTwelfthPolynomial (f ω) (v ω) ∂P) ≤ gaussianTwelfthPolynomial a b := by
    simp only [gaussianTwelfthPolynomial]
    have e₆ := integral_add (((((hfi.add hi51).add hi42).add hi33).add hi24).add hi15) hi06
    have e₅ := integral_add ((((hfi.add hi51).add hi42).add hi33).add hi24) hi15
    have e₄ := integral_add (((hfi.add hi51).add hi42).add hi33) hi24
    have e₃ := integral_add ((hfi.add hi51).add hi42) hi33
    have e₂ := integral_add (hfi.add hi51) hi42
    have e₁ := integral_add hfi hi51
    simp only [Pi.add_apply] at e₆ e₅ e₄ e₃ e₂ e₁
    rw [e₆, e₅, e₄, e₃, e₂, e₁]
    simp only [integral_const_mul]
    rw [← rpow_sixth_pow_six hfa, ← rpow_sixth_pow_six hvb]
    change a ^ 6 + 66 * (∫ ω, f ω ^ 5 * v ω ∂P) + 1485 * (∫ ω, f ω ^ 4 * v ω ^ 2 ∂P) +
      13860 * (∫ ω, f ω ^ 3 * v ω ^ 3 ∂P) + 51975 * (∫ ω, f ω ^ 2 * v ω ^ 4 ∂P) +
      62370 * (∫ ω, f ω * v ω ^ 5 ∂P) + 10395 * b ^ 6 ≤ _
    linarith only [h51.2, h42.2, h33.2, h24.2, h15.2]
  have hPoly : gaussianTwelfthPolynomial a b ≤ (a + 11 * b) ^ 6 := by
    rw [← sub_nonneg]
    have he : (a + 11 * b) ^ 6 - gaussianTwelfthPolynomial a b =
        330 * a ^ 4 * b ^ 2 + 12760 * a ^ 3 * b ^ 3 + 167640 * a ^ 2 * b ^ 4 +
        903936 * a * b ^ 5 + 1761166 * b ^ 6 := by unfold gaussianTwelfthPolynomial; ring
    rw [he]
    positivity
  have hNonneg : 0 ≤ ∫ ω, gaussianTwelfthPolynomial (f ω) (v ω) ∂P := by
    apply integral_nonneg
    intro ω
    unfold gaussianTwelfthPolynomial
    have h₁ := hf₀ ω
    have h₂ := hv₀ ω
    positivity
  refine (Real.rpow_le_rpow hNonneg (hInt.trans hPoly) (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num [a, b]

/-- The same estimate in the natural incoming-state variable. The covariance
is `v`, while the polynomial is in the square of the state. -/
theorem sixthRoot_twelfth_le_of_gaussian_step {X Y v : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) (hv : AEStronglyMeasurable v P)
    (hv₀ : ∀ ω, 0 ≤ v ω)
    (hXi : Integrable (fun ω ↦ X ω ^ 12) P) (hvi : Integrable (fun ω ↦ v ω ^ 6) P)
    (hstep : (∫ ω, Y ω ^ 12 ∂P) = ∫ ω, gaussianTwelfthPolynomial (X ω ^ 2) (v ω) ∂P) :
    (∫ ω, Y ω ^ 12 ∂P) ^ (1 / 6 : ℝ) ≤
      (∫ ω, X ω ^ 12 ∂P) ^ (1 / 6 : ℝ) + 11 * (∫ ω, v ω ^ 6 ∂P) ^ (1 / 6 : ℝ) := by
  rw [hstep]
  have h := gaussianTwelfthPolynomial_integral_sixthRoot_le
    ((continuous_id.pow 2).comp_aestronglyMeasurable hX) hv (fun _ ↦ sq_nonneg _) hv₀
    (by simpa only [← pow_mul] using hXi) hvi
  simpa only [← pow_mul] using h

/-- Iterate the exact conditional Gaussian step from zero. The bound sums
the individual $L^6$ variance norms and is uniform in the number of
increments. -/
theorem sixthRoot_twelfth_chronological_gaussian_le
    (S V : ℕ → Ω → ℝ) (hzero : S 0 = 0)
    (hS : ∀ j, AEStronglyMeasurable (S j) P)
    (hV : ∀ j, AEStronglyMeasurable (V j) P) (hV₀ : ∀ j ω, 0 ≤ V j ω)
    (hSi : ∀ j, Integrable (fun ω ↦ S j ω ^ 12) P)
    (hVi : ∀ j, Integrable (fun ω ↦ V j ω ^ 6) P)
    (hstep : ∀ j, (∫ ω, S (j + 1) ω ^ 12 ∂P) =
      ∫ ω, gaussianTwelfthPolynomial (S j ω ^ 2) (V j ω) ∂P) (k : ℕ) :
    (∫ ω, S k ω ^ 12 ∂P) ^ (1 / 6 : ℝ) ≤
      11 * ∑ j ∈ Finset.range k, (∫ ω, V j ω ^ 6 ∂P) ^ (1 / 6 : ℝ) := by
  induction k with
  | zero => norm_num [hzero, Real.zero_rpow]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    exact (sixthRoot_twelfth_le_of_gaussian_step (hS k) (hV k) (hV₀ k) (hSi k) (hVi k)
      (hstep k)).trans (add_le_add_right ih _)

end SBM
