import SBM.JointWeakPastTests
import SBM.WeakTestedExpectation

open MeasureTheory Set Filter Topology

namespace SBM

variable [MeasurableSpace TemperedJointLawSpace] [OpensMeasurableSpace TemperedJointLawSpace]

/-- Uniform L² control lets a continuous tested increment pass through
weak convergence even when the prelimit conditional identity is only
asymptotically exact. -/
theorem jointCompletedPast_momentTest_eq_zero_at_weak_limit
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {Q : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 Q)) (s : ℝ)
    {D : TemperedJointLawSpace → ℝ} (hD : Continuous D) {M : ℝ}
    (hMom : ∀ n, Integrable (fun u => D u ^ 2) (P n : Measure TemperedJointLawSpace) ∧
      (∫ u, D u ^ 2 ∂(P n : Measure TemperedJointLawSpace)) ≤ M)
    (h : ∀ (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      Tendsto (fun n => ∫ u, G (J.restrict (jointPastObservations s u)) * D u
        ∂(P n : Measure TemperedJointLawSpace)) atTop (𝓝 0))
    {g : TemperedJointLawSpace → ℝ}
    (hg : Measurable[jointCompletedPast (Q : Measure TemperedJointLawSpace) s] g)
    {C : ℝ} (hC : ∀ᵐ u ∂(Q : Measure TemperedJointLawSpace), ‖g u‖ ≤ C) :
    ∫ u, g u * D u ∂(Q : Measure TemperedJointLawSpace) = 0 := by
  have hQ := nonnegative_moment_bound_at_weak_limit hWeak (hD.pow 2)
    (fun _ => sq_nonneg _) hMom
  have hDI : Integrable D (Q : Measure TemperedJointLawSpace) :=
    ((memLp_two_iff_integrable_sq hD.measurable.aestronglyMeasurable).mpr hQ.1).integrable (by norm_num)
  apply integral_mul_eq_zero_of_jointCompletedPast_cylinders hDI s ?_ hg hC
  intro J G
  let b (u : TemperedJointLawSpace) := G (J.restrict (jointPastObservations s u))
  have hb : Continuous b :=
    G.continuous.comp (continuous_pi fun j => continuous_jointPastObservation s j)
  have hBound (u : TemperedJointLawSpace) : b u ^ 2 ≤ ‖G‖ ^ 2 := by
    have hNorm := pow_le_pow_left₀ (norm_nonneg (b u)) (G.norm_coe_le_norm _) 2
    simpa only [Real.norm_eq_abs, sq_abs] using hNorm
  have hMom' (n : ℕ) :
      Integrable (fun u => |b u * D u| ^ (2 : ℝ)) (P n : Measure TemperedJointLawSpace) ∧
        (∫ u, |b u * D u| ^ (2 : ℝ) ∂(P n : Measure TemperedJointLawSpace)) ≤ ‖G‖ ^ 2 * M := by
    have hPow (u : TemperedJointLawSpace) : |b u * D u| ^ (2 : ℝ) = b u ^ 2 * D u ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, mul_pow]
    have hUpper (u : TemperedJointLawSpace) : |b u * D u| ^ (2 : ℝ) ≤ ‖G‖ ^ 2 * D u ^ 2 := by
      rw [hPow]
      exact mul_le_mul_of_nonneg_right (hBound u) (sq_nonneg _)
    have hMeas : Measurable (fun u => |b u * D u| ^ (2 : ℝ)) := by
      simp_rw [hPow]
      exact ((hb.pow 2).mul (hD.pow 2)).measurable
    have hI := (hMom n).1.const_mul (‖G‖ ^ 2)
    have hF := hI.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hUpper u)
    refine ⟨hF, (integral_mono_ae hF hI (ae_of_all _ hUpper)).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hMom n).2 (sq_nonneg _)
  have hlim := tendsto_integral_of_weak_of_uniform_rpow hWeak (hb.mul hD) (by norm_num : 1 < (2 : ℝ)) hMom'
  exact tendsto_nhds_unique hlim (h J G)

end SBM
