import SBM.TemperedTestedDriftMoments

open MeasureTheory Set

namespace SBM

private theorem continuous_abs_bound_of_compactSupport {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : ∃ K, ∀ x, |φ x| ≤ K := by
  obtain ⟨B, hB⟩ := (hc.image hφ.abs).bddAbove
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

/-- All elementary integrability, support, and size bounds needed by
the tested heat equation follow from one compact C² test. -/
theorem exists_compactSmoothTest_bounds {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Continuous (deriv (deriv φ)) ∧ HasCompactSupport (deriv (deriv φ)) ∧
      Integrable φ ∧ Integrable (fun x => φ x ^ 2) ∧ Integrable (deriv (deriv φ)) ∧
      ∃ R K D E : ℝ, 0 ≤ R ∧
        (∀ x ∉ Icc (-R) R, φ x = 0) ∧ (∀ x ∉ Icc (-R) R, deriv (deriv φ) x = 0) ∧
        (∀ x, |φ x| ≤ K) ∧ (∀ x, |deriv φ x| ≤ D) ∧ (∀ x, |deriv (deriv φ) x| ≤ E) := by
  have hψ : Continuous (deriv (deriv φ)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hφ.continuous_iteratedDeriv 2 le_rfl
  have hδ : Continuous (deriv φ) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      hφ.continuous_iteratedDeriv 1 (by decide)
  have hψc : HasCompactSupport (deriv (deriv φ)) := hc.deriv.deriv
  have hφ₂ : HasCompactSupport (fun x => φ x ^ 2) :=
    by simpa only [pow_two] using (hc.mul_left : HasCompactSupport (φ * φ))
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hi₂ : Integrable (fun x => φ x ^ 2) := (hφ.continuous.pow 2).integrable_of_hasCompactSupport hφ₂
  have hiψ : Integrable (deriv (deriv φ)) := hψ.integrable_of_hasCompactSupport hψc
  obtain ⟨r, hr⟩ := (hc.union hψc).isBounded.subset_closedBall (0 : ℝ)
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hball : Metric.closedBall (0 : ℝ) R = Icc (-R) R := by
    ext x
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, mem_Icc]
    exact abs_le
  have hSupp : tsupport φ ∪ tsupport (deriv (deriv φ)) ⊆ Icc (-R) R := by
    rw [← hball]
    exact hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨K, hK⟩ := continuous_abs_bound_of_compactSupport hφ.continuous hc
  obtain ⟨D, hD⟩ := continuous_abs_bound_of_compactSupport hδ hc.deriv
  obtain ⟨E, hE⟩ := continuous_abs_bound_of_compactSupport hψ hψc
  exact ⟨hψ, hψc, hi, hi₂, hiψ, R, K, D, E, hR,
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hSupp (Or.inl h)),
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hSupp (Or.inr h)), hK, hD, hE⟩

end SBM
