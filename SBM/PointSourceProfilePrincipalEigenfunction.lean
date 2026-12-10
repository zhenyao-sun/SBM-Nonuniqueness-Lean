import SBM.PointSourceProfileOUGenerator
import SBM.OrnsteinUhlenbeckPrincipalExponent

open MeasureTheory Filter Set
open scoped Topology NNReal BoundedContinuousFunction InnerProductSpace

namespace SBM

/-- A common exponential eigenvector of the killed semigroup satisfies
the weak generator equation on the compactly supported test domain. -/
theorem ouKilledL2Semigroup_weak_generator_of_eigenvector {F : ℝ → ℝ}
    (hF : Continuous F) {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B)
    {φ : GaussianL2} {ℓ : ℝ}
    (hφ : ∀ t : ℝ≥0, ouKilledL2Semigroup hF.measurable hFB t φ =
      Real.exp (-ℓ * (t : ℝ)) • φ)
    (f : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 3 (f : ℝ → ℝ)) (hs : HasCompactSupport (f : ℝ → ℝ)) :
    ∃ hL : MemLp (fun x => ouFreeDifferential f x - F x * f x) 2 pointSourceStandardGaussian,
      ⟪hL.toLp (fun x => ouFreeDifferential f x - F x * f x), φ⟫_ℝ =
        -ℓ * ⟪ouBoundedToLp f, φ⟫_ℝ := by
  let T := ouKilledL2Semigroup hF.measurable hFB
  let v := ouBoundedToLp f
  obtain ⟨hL, hgen⟩ := tendsto_ouKilledL2_generator_compactSupport hF hFB f hf hs
  let w := hL.toLp (fun x => ouFreeDifferential f x - F x * f x)
  refine ⟨hL, ?_⟩
  change ⟪w, φ⟫_ℝ = -ℓ * ⟪v, φ⟫_ℝ
  change Tendsto (fun t : ℝ => t⁻¹ • (T (Real.toNNReal t) v - v))
    (𝓝[>] 0) (𝓝 w) at hgen
  have hinner : Tendsto (fun t : ℝ => ⟪t⁻¹ • (T (Real.toNNReal t) v - v), φ⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪w, φ⟫_ℝ) := hgen.inner tendsto_const_nhds
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-ℓ * t)) (-ℓ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-ℓ)).exp
  have hscalar : Tendsto (fun t : ℝ => (t⁻¹ * (Real.exp (-ℓ * t) - 1)) * ⟪v, φ⟫_ℝ)
      (𝓝[>] 0) (𝓝 (-ℓ * ⟪v, φ⟫_ℝ)) := by
    simpa only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul] using
      hd.tendsto_slope_zero_right.mul_const ⟪v, φ⟫_ℝ
  refine tendsto_nhds_unique hinner (hscalar.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  have htco : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht₀.le
  have heq : T (Real.toNNReal t) = ouKilledL2Operator hF.measurable hFB ht₀ := by
    have htpos : 0 < (Real.toNNReal t : ℝ) := htco.symm ▸ ht₀
    rw [show T = ouKilledL2Semigroup hF.measurable hFB from rfl,
      ouKilledL2Semigroup_of_pos hF.measurable hFB htpos]
    revert htpos
    rw [htco]
    intro _
    rfl
  have hsym := (isSelfAdjoint_ouKilledL2Operator hF.measurable hFB ht₀).isSymmetric v φ
  change ⟪ouKilledL2Operator hF.measurable hFB ht₀ v, φ⟫_ℝ =
    ⟪v, ouKilledL2Operator hF.measurable hFB ht₀ φ⟫_ℝ at hsym
  rw [← heq] at hsym
  have heig : T (Real.toNNReal t) φ = Real.exp (-ℓ * t) • φ := by
    simpa only [htco] using hφ (Real.toNNReal t)
  rw [real_inner_smul_left, inner_sub_left, hsym, heig, real_inner_smul_right]
  ring

/-- The actual infinite-strength point-source profile has a strictly
positive principal eigenvector. Its Gaussian weak generator equation and
the exact exponential eigenvalue are valid for the same profile. -/
theorem exists_pointSourceProfile_principalEigenfunction {d : ℝ} (hd : 0 < d)
    (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F, ∃ hFB : (∀ x, F x ∈ Icc 0 B),
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u →
          ∀ x, F x - u (1, x) ∈ Icc 0 e) ∧
      ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∃ φ : GaussianL2,
        ‖φ‖ = 1 ∧ (∀ᵐ x ∂pointSourceStandardGaussian, 0 < φ x) ∧
        (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ℓ * (t : ℝ)) ∧
          ouKilledL2Semigroup hF.measurable hFB t φ = Real.exp (-ℓ * (t : ℝ)) • φ) ∧
        ∀ (f : ℝ →ᵇ ℝ), ContDiff ℝ 3 (f : ℝ → ℝ) → HasCompactSupport (f : ℝ → ℝ) →
          ∃ hL : MemLp (fun x => ouFreeDifferential f x - F x * f x) 2 pointSourceStandardGaussian,
            ⟪hL.toLp (fun x => ouFreeDifferential f x - F x * f x), φ⟫_ℝ =
              -ℓ * ⟪ouBoundedToLp f, φ⟫_ℝ := by
  obtain ⟨B, hB, F, hF, hFB, hconv, _⟩ := exists_pointSourceProfile_ouGenerator hd hd'
  obtain ⟨ℓ, hℓ, _, φ, hφ, hφpos, he⟩ := exists_ouKilledL2Semigroup_principalExponent hF.measurable hFB
  exact ⟨B, hB, F, hF, hFB, hconv, ℓ, hℓ, φ, hφ, hφpos, he,
    fun f hf hs => ouKilledL2Semigroup_weak_generator_of_eigenvector hF hFB
      (fun t => (he t).2) f hf hs⟩

end SBM
