import SBM.TemperedJointPastCompletion
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory Set Filter Topology

namespace SBM

variable [MeasurableSpace TemperedJointLawSpace] [OpensMeasurableSpace TemperedJointLawSpace]

/-- A bounded continuous future test orthogonal to every continuous
joint past cylinder preserves those identities under weak convergence. -/
theorem jointCylinderTest_eq_zero_at_weak_limit
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {Q : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 Q)) (s : ℝ)
    (D : BoundedContinuousFunction TemperedJointLawSpace ℝ)
    (h : ∀ n (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ u, G (J.restrict (jointPastObservations s u)) * D u ∂(P n : Measure TemperedJointLawSpace) = 0) :
    ∀ (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ u, G (J.restrict (jointPastObservations s u)) * D u ∂(Q : Measure TemperedJointLawSpace) = 0 := by
  intro J G
  let read : C(TemperedJointLawSpace, J → ℝ) :=
    ⟨fun u => J.restrict (jointPastObservations s u), continuous_pi fun j => continuous_jointPastObservation s j⟩
  let H := G.compContinuous read * D
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak H
  have hEq (n : ℕ) : (∫ u, H u ∂(P n : Measure TemperedJointLawSpace)) = 0 := h n J G
  exact tendsto_nhds_unique hT (by simp only [hEq]; exact tendsto_const_nhds)

/-- The bounded future identity also holds against any bounded test
in the completed joint past of the limit law. -/
theorem jointCompletedPastTest_eq_zero_at_weak_limit
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {Q : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 Q)) (s : ℝ)
    (D : BoundedContinuousFunction TemperedJointLawSpace ℝ)
    (h : ∀ n (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ u, G (J.restrict (jointPastObservations s u)) * D u ∂(P n : Measure TemperedJointLawSpace) = 0)
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointCompletedPast (Q : Measure TemperedJointLawSpace) s] g)
    {C : ℝ} (hC : ∀ᵐ u ∂(Q : Measure TemperedJointLawSpace), ‖g u‖ ≤ C) :
    ∫ u, g u * D u ∂(Q : Measure TemperedJointLawSpace) = 0 :=
  integral_mul_eq_zero_of_jointCompletedPast_cylinders (D.integrable _) s
    (jointCylinderTest_eq_zero_at_weak_limit hWeak s D h) hg hC

/-- A bounded complex observable preserves its conditional mean
against completed joint-past tests under weak convergence. -/
theorem jointCompletedPast_complex_mean_at_weak_limit
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {Q : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 Q)) (s : ℝ)
    (D : BoundedContinuousFunction TemperedJointLawSpace ℂ) (c : ℂ)
    (h : ∀ n (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      (∫ u, (G (J.restrict (jointPastObservations s u)) : ℂ) * D u ∂(P n : Measure TemperedJointLawSpace)) =
        (∫ u, (G (J.restrict (jointPastObservations s u)) : ℂ) ∂(P n : Measure TemperedJointLawSpace)) * c)
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointCompletedPast (Q : Measure TemperedJointLawSpace) s] g)
    {C : ℝ} (hC : ∀ᵐ u ∂(Q : Measure TemperedJointLawSpace), ‖g u‖ ≤ C) :
    (∫ u, (g u : ℂ) * D u ∂(Q : Measure TemperedJointLawSpace)) =
      (∫ u, (g u : ℂ) ∂(Q : Measure TemperedJointLawSpace)) * c := by
  let E := D - BoundedContinuousFunction.const _ c
  have hE (u : TemperedJointLawSpace) : E u = D u - c := rfl
  let Dr : BoundedContinuousFunction TemperedJointLawSpace ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun u => (E u).re)
      (Complex.continuous_re.comp E.continuous) ‖E‖
      (fun u => (Complex.abs_re_le_norm _).trans (E.norm_coe_le_norm u))
  let Di : BoundedContinuousFunction TemperedJointLawSpace ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun u => (E u).im)
      (Complex.continuous_im.comp E.continuous) ‖E‖
      (fun u => (Complex.abs_im_le_norm _).trans (E.norm_coe_le_norm u))
  have hCenter {μ : Measure TemperedJointLawSpace} {b : TemperedJointLawSpace → ℝ}
      (hD : Integrable (fun u => (b u : ℂ) * D u) μ)
      (hb : Integrable (fun u => (b u : ℂ)) μ) :
      (∫ u, (b u : ℂ) * E u ∂μ) =
        (∫ u, (b u : ℂ) * D u ∂μ) - (∫ u, (b u : ℂ) ∂μ) * c := by
    simp only [hE, mul_sub]
    rw [integral_sub hD (hb.mul_const c), integral_mul_const]
  have hPre (n : ℕ) (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ) :
      (∫ u, G (J.restrict (jointPastObservations s u)) * Dr u ∂(P n : Measure TemperedJointLawSpace)) = 0 ∧
        (∫ u, G (J.restrict (jointPastObservations s u)) * Di u ∂(P n : Measure TemperedJointLawSpace)) = 0 := by
    let b (u : TemperedJointLawSpace) := G (J.restrict (jointPastObservations s u))
    have hb : Continuous b := G.continuous.comp (continuous_pi fun j => continuous_jointPastObservation s j)
    let b' : BoundedContinuousFunction TemperedJointLawSpace ℂ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun u => (b u : ℂ))
        (Complex.continuous_ofReal.comp hb) ‖G‖ (fun u => by
          rw [Complex.norm_real]
          exact G.norm_coe_le_norm _)
    have h0 : (∫ u, (b u : ℂ) * E u ∂(P n : Measure TemperedJointLawSpace)) = 0 := by
      rw [hCenter ((b' * D).integrable _) (b'.integrable _), h n J G, sub_self]
    have hi : Integrable (fun u => (b u : ℂ) * E u) (P n : Measure TemperedJointLawSpace) :=
      (b' * E).integrable _
    have hr := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    change RCLike.re (K := ℂ) (∫ u, (b u : ℂ) * E u ∂(P n : Measure TemperedJointLawSpace)) = 0 at hr
    change RCLike.im (K := ℂ) (∫ u, (b u : ℂ) * E u ∂(P n : Measure TemperedJointLawSpace)) = 0 at him
    rw [← integral_re hi] at hr
    rw [← integral_im hi] at him
    exact ⟨by simpa [Dr, b, RCLike.re_to_complex, Complex.mul_re] using hr,
      by simpa [Di, b, RCLike.im_to_complex, Complex.mul_im] using him⟩
  obtain ⟨g₀, hg₀, hgg₀⟩ := jointCompletedPast_test_version hg
  have hgm : AEMeasurable g (Q : Measure TemperedJointLawSpace) :=
    ((hg₀.mono (jointRawPast_le_ambient s) le_rfl).aemeasurable).congr hgg₀.symm
  have hBound (F : BoundedContinuousFunction TemperedJointLawSpace ℂ) :
      Integrable (fun u => (g u : ℂ) * F u) (Q : Measure TemperedJointLawSpace) := by
    apply Integrable.of_bound
      ((Complex.measurable_ofReal.comp_aemeasurable hgm).mul F.continuous.measurable.aemeasurable).aestronglyMeasurable
      (C * ‖F‖)
    filter_upwards [hC] with u hu
    change ‖(g u : ℂ) * F u‖ ≤ C * ‖F‖
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul hu (F.norm_coe_le_norm u) (norm_nonneg _) ((norm_nonneg _).trans hu)
  have hgI : Integrable (fun u => (g u : ℂ)) (Q : Measure TemperedJointLawSpace) := by
    simpa using hBound (BoundedContinuousFunction.const _ 1)
  have hReal := jointCompletedPastTest_eq_zero_at_weak_limit hWeak s Dr (fun n J G => (hPre n J G).1) hg hC
  have hImag := jointCompletedPastTest_eq_zero_at_weak_limit hWeak s Di (fun n J G => (hPre n J G).2) hg hC
  have hZero : (∫ u, (g u : ℂ) * E u ∂(Q : Measure TemperedJointLawSpace)) = 0 := by
    apply Complex.ext
    · change RCLike.re (K := ℂ) (∫ u, (g u : ℂ) * E u ∂(Q : Measure TemperedJointLawSpace)) = 0
      rw [← integral_re (hBound E)]
      simpa [Dr, RCLike.re_to_complex, Complex.mul_re] using hReal
    · change RCLike.im (K := ℂ) (∫ u, (g u : ℂ) * E u ∂(Q : Measure TemperedJointLawSpace)) = 0
      rw [← integral_im (hBound E)]
      simpa [Di, RCLike.im_to_complex, Complex.mul_im] using hImag
  exact sub_eq_zero.mp ((hCenter (hBound D) hgI).symm.trans hZero)

end SBM
