import SBM.InfinitePointSourceProfileDifferentialIdentities
import SBM.OrnsteinUhlenbeckSmoothCutoff

open MeasureTheory Set
open scoped NNReal ContDiff

namespace SBM

private theorem contDiff_relativeProfile {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => v x / heatKernel 1 x) := by
  have hp : ContDiff ℝ ∞ (heatKernel 1) := by
    have he : heatKernel 1 = fun x : ℝ =>
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
      funext x
      simp [heatKernel, zero_lt_one]
    rw [he]
    fun_prop
  exact hv.div hp (fun x => (heatKernel_pos zero_lt_one x).ne')

/-- The actual infinite-strength profile gives eigenfunction identities for
both killed semigroups. The relative profile has eigenvalue (e^{-t/2})
under half killing and its relative spatial derivative has eigenvalue
(e^{-t}) under full killing. -/
theorem exists_pointSourceProfile_relative_semigroup_identities {d : ℝ}
    (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : ContDiff ℝ ∞ F,
      (∀ x, 0 ≤ F x ∧ F x ≤ C * Real.exp (-d * x ^ 2)) ∧
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, F x - u (1, x) ∈ Icc 0 e) ∧
      (∀ x, deriv (deriv F) x + x * deriv F x + 2 * F x - F x ^ 2 = 0) ∧
      ∃ hFB : (∀ x, F x ∈ Icc 0 C), ∃ hhalf : (∀ x, F x / 2 ∈ Icc 0 (C / 2)),
      let f := fun x => F x / heatKernel 1 x
      let g := fun x => deriv F x / heatKernel 1 x
      ∃ hf : MemLp f 2 pointSourceStandardGaussian, ∃ hg : MemLp g 2 pointSourceStandardGaussian,
        ∀ t : ℝ≥0,
          ouKilledL2Semigroup (hF.continuous.div_const 2).measurable hhalf t (hf.toLp f) =
            Real.exp (-(t : ℝ) / 2) • hf.toLp f ∧
          ouKilledL2Semigroup hF.continuous.measurable hFB t (hg.toLp g) =
            Real.exp (-(t : ℝ)) • hg.toLp g := by
  obtain ⟨C, hC, F, hF, hbar, hconv, hode, ⟨hf, hf', hg, hg'⟩, hdiff⟩ :=
    exists_pointSourceProfile_relative_differential_identities hd hd'
  have hFB (x : ℝ) : F x ∈ Icc 0 C :=
    ⟨(hbar x).1, (hbar x).2.trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by linarith)) (sq_nonneg x))))⟩
  have hhalf (x : ℝ) : F x / 2 ∈ Icc 0 (C / 2) :=
    ⟨div_nonneg (hFB x).1 (by norm_num), div_le_div_of_nonneg_right (hFB x).2 (by norm_num)⟩
  refine ⟨C, hC, F, hF, hbar, hconv, hode, hFB, hhalf, hf, hg, fun t => ⟨?_, ?_⟩⟩
  · have h := ouKilledL2Semigroup_eigenvector_of_smooth_profile (hF.continuous.div_const 2)
      hhalf (contDiff_relativeProfile hF) hf hf' (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (fun x => (hdiff x).1) t
    simpa only [show -(1 / 2 : ℝ) * (t : ℝ) = -(t : ℝ) / 2 by ring] using h
  · have h := ouKilledL2Semigroup_eigenvector_of_smooth_profile hF.continuous hFB
      (contDiff_relativeProfile (contDiff_infty_iff_deriv.mp hF).2) hg hg' zero_le_one
      (fun x => by simpa only [neg_mul, one_mul] using (hdiff x).2) t
    simpa only [neg_mul, one_mul] using h

end SBM
