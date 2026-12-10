import SBM.OrnsteinUhlenbeckPotentialGenerator
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction NNReal

namespace SBM

/-- Smooth compactly supported tests have uniformly bounded first three
derivatives, as required by the strong generator theorem. -/
private theorem compactlySupported_test_derivative_bounds (f : ℝ →ᵇ ℝ)
    (hf : ContDiff ℝ 3 (f : ℝ → ℝ)) (hs : HasCompactSupport (f : ℝ → ℝ)) :
    ∃ M ≥ (0 : ℝ), (∀ x, |deriv (f : ℝ → ℝ) x| ≤ M) ∧
      (∀ x, |iteratedDeriv 2 (f : ℝ → ℝ) x| ≤ M) ∧
      (∀ x, |iteratedDeriv 3 (f : ℝ → ℝ) x| ≤ M) := by
  have hs' (n : ℕ) : HasCompactSupport (iteratedDeriv n (f : ℝ → ℝ)) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hs
    | succ n ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
  let g₁ := ofCompactSupport
    (iteratedDeriv 1 (f : ℝ → ℝ)) (hf.continuous_iteratedDeriv 1 (by norm_num)) (hs' 1)
  let g₂ := ofCompactSupport
    (iteratedDeriv 2 (f : ℝ → ℝ)) (hf.continuous_iteratedDeriv 2 (by norm_num)) (hs' 2)
  let g₃ := ofCompactSupport
    (iteratedDeriv 3 (f : ℝ → ℝ)) (hf.continuous_iteratedDeriv 3 (by norm_num)) (hs' 3)
  refine ⟨‖g₁‖ + ‖g₂‖ + ‖g₃‖, by positivity, ?_, ?_, ?_⟩
  · intro x
    have h := g₁.norm_coe_le_norm x
    change |iteratedDeriv 1 (f : ℝ → ℝ) x| ≤ ‖g₁‖ at h
    rw [iteratedDeriv_one] at h
    linarith [norm_nonneg g₂, norm_nonneg g₃]
  · intro x
    have h := g₂.norm_coe_le_norm x
    change |iteratedDeriv 2 (f : ℝ → ℝ) x| ≤ ‖g₂‖ at h
    linarith [norm_nonneg g₁, norm_nonneg g₃]
  · intro x
    have h := g₃.norm_coe_le_norm x
    change |iteratedDeriv 3 (f : ℝ → ℝ) x| ≤ ‖g₃‖ at h
    linarith [norm_nonneg g₁, norm_nonneg g₂]

/-- The exact differential expression (L-F) on compactly supported
(C^3) tests in the Gaussian Hilbert space. -/
theorem tendsto_ouKilledL2_generator_compactSupport {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (f : ℝ →ᵇ ℝ)
    (hf : ContDiff ℝ 3 (f : ℝ → ℝ)) (hs : HasCompactSupport (f : ℝ → ℝ)) :
    ∃ hL : MemLp (fun x => ouFreeDifferential f x - F x * f x) 2 pointSourceStandardGaussian,
      Tendsto (fun t : ℝ => t⁻¹ •
        (ouKilledL2Semigroup hF.measurable hFB (Real.toNNReal t) (ouBoundedToLp f) - ouBoundedToLp f))
        (𝓝[>] 0) (𝓝 (hL.toLp (fun x => ouFreeDifferential f x - F x * f x))) := by
  obtain ⟨M, hM, h₁, h₂, h₃⟩ := compactlySupported_test_derivative_bounds f hf hs
  exact tendsto_ouKilledL2_generator hF hFB f hf hM h₁ h₂ h₃

/-- The potential given by the actual infinite-strength point-source
profile admits the verified killed differential generator. -/
theorem exists_pointSourceProfile_ouGenerator {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F, ∃ hFB : (∀ x, F x ∈ Icc 0 B),
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u →
          ∀ x, F x - u (1, x) ∈ Icc 0 e) ∧
      ∀ (f : ℝ →ᵇ ℝ), ContDiff ℝ 3 (f : ℝ → ℝ) → HasCompactSupport (f : ℝ → ℝ) →
        ∃ hL : MemLp (fun x => ouFreeDifferential f x - F x * f x) 2 pointSourceStandardGaussian,
          Tendsto (fun t : ℝ => t⁻¹ •
            (ouKilledL2Semigroup hF.measurable hFB (Real.toNNReal t) (ouBoundedToLp f) - ouBoundedToLp f))
            (𝓝[>] 0) (𝓝 (hL.toLp (fun x => ouFreeDifferential f x - F x * f x))) := by
  obtain ⟨B, hB, L, F, hFL, hBar, _, hConv⟩ := exists_pointSourceProfile_uniform hd hd'
  have hFB (x : ℝ) : F x ∈ Icc 0 B := by
    refine ⟨(hBar x).1, (hBar x).2.trans ?_⟩
    change B / 1 * Real.exp (-d * x ^ 2 / 1) ≤ B
    simp only [div_one]
    exact mul_le_of_le_one_right hB.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg x)))
  exact ⟨B, hB, F, hFL.continuous, hFB, hConv,
    fun f hf hs => tendsto_ouKilledL2_generator_compactSupport hFL.continuous hFB f hf hs⟩

end SBM
