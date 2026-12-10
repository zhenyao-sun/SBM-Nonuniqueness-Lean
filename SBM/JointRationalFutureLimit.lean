import SBM.JointRationalFuturePhase
import SBM.JointWeakPastTests

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace SBM

noncomputable def rationalFutureValue {n : ℕ} (r : Fin n → RationalNoiseInterval)
    (a : Fin n → ℝ) (u : TemperedJointLawSpace) : ℝ :=
  ∑ j, a j * (r j).increment u.2.2

noncomputable def rationalFutureVariance {n : ℕ} (r : Fin n → RationalNoiseInterval)
    (a : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j * rectangleCovariance (r i).rectangle (r j).rectangle

theorem continuous_rationalFutureValue {n : ℕ} (r : Fin n → RationalNoiseInterval)
    (a : Fin n → ℝ) : Continuous (rationalFutureValue r a) :=
  continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((r j).continuous_increment.comp (continuous_snd.comp continuous_snd))

private theorem continuous_gaussianPhase (ξ : ℝ) : Continuous (gaussianPhase ξ) := by
  unfold gaussianPhase
  fun_prop

/-- Gaussian phases of future rational rectangles preserve their factorization
against every bounded completed-past test in the weak limit. -/
theorem jointCompletedPast_rationalFuturePhase_at_weak_limit
    [MeasurableSpace TemperedJointLawSpace] [OpensMeasurableSpace TemperedJointLawSpace]
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {Q : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 Q)) (s : ℝ) {n : ℕ} (r : Fin n → RationalNoiseInterval)
    (a : Fin n → ℝ) (ξ : ℝ)
    (h : ∀ k (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      (∫ u, (G (J.restrict (jointPastObservations s u)) : ℂ) *
        gaussianPhase ξ (rationalFutureValue r a u) ∂(P k : Measure TemperedJointLawSpace)) =
      (∫ u, (G (J.restrict (jointPastObservations s u)) : ℂ) ∂(P k : Measure TemperedJointLawSpace)) *
        Complex.exp (-(ξ ^ 2 * rationalFutureVariance r a / 2 : ℝ)))
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointCompletedPast (Q : Measure _) s] g)
    {C : ℝ} (hC : ∀ᵐ u ∂(Q : Measure _), ‖g u‖ ≤ C) :
    (∫ u, (g u : ℂ) * gaussianPhase ξ (rationalFutureValue r a u) ∂(Q : Measure _)) =
      (∫ u, (g u : ℂ) ∂(Q : Measure _)) *
        Complex.exp (-(ξ ^ 2 * rationalFutureVariance r a / 2 : ℝ)) :=
  jointCompletedPast_complex_mean_at_weak_limit hWeak s
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun u => gaussianPhase ξ (rationalFutureValue r a u))
      ((continuous_gaussianPhase ξ).comp (continuous_rationalFutureValue r a))
      1 (fun u => (norm_gaussianPhase ξ (rationalFutureValue r a u)).le))
    _ h hg hC

private def RationalNoiseInterval.clipStart (r : RationalNoiseInterval) (s : ℝ) : RationalNoiseInterval :=
  ⟨r.index, max s r.start, max s r.stop, r.nonneg_start.trans (le_max_right _ _),
    max_le_max le_rfl r.start_le_stop⟩

private theorem continuous_clipStart_increment (r : RationalNoiseInterval) (B : BrownianCoordinatePathSpace) :
    Continuous (fun s => (r.clipStart s).increment B) := by
  have h₁ : Continuous (fun s : ℝ => (⟨max s r.start, r.nonneg_start.trans (le_max_right _ _)⟩ : Ici (0 : ℝ))) :=
    (continuous_id.max continuous_const).subtype_mk _
  have h₂ : Continuous (fun s : ℝ =>
      (⟨max s r.stop, (r.nonneg_start.trans r.start_le_stop).trans (le_max_right _ _)⟩ : Ici (0 : ℝ))) :=
    (continuous_id.max continuous_const).subtype_mk _
  exact ((B r.index).continuous.comp h₂).sub ((B r.index).continuous.comp h₁)

private theorem continuous_clipStart_covariance (r q : RationalNoiseInterval) :
    Continuous (fun s => rectangleCovariance (r.clipStart s).rectangle (q.clipStart s).rectangle) := by
  simp only [rectangleCovariance_eq, RationalNoiseInterval.rectangle, rationalSpatialRectangle,
    RationalNoiseInterval.clipStart]
  fun_prop

private theorem clipStart_eq_of_le (r : RationalNoiseInterval) {s : ℝ} (h : s ≤ r.start) :
    r.clipStart s = r := by
  cases r
  simp [RationalNoiseInterval.clipStart, max_eq_right h, max_eq_right (h.trans (RationalNoiseInterval.start_le_stop _))]

/-- Approaching the start from above extends Gaussian future independence to
the right-continuous augmentation. Both rectangle endpoints are clipped, so
the argument includes rectangles of zero time length. -/
theorem jointRightPast_rationalFuturePhase_of_completed
    [MeasurableSpace TemperedJointLawSpace] [OpensMeasurableSpace TemperedJointLawSpace]
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (h : ∀ (s : ℝ), 0 ≤ s → ∀ (n : ℕ) (r : Fin n → RationalNoiseInterval) (a : Fin n → ℝ),
      (∀ j, s ≤ (r j).start) → ∀ (ξ : ℝ) {g : TemperedJointLawSpace → ℝ},
      Measurable[jointCompletedPast μ s] g → ∀ {C : ℝ}, (∀ᵐ u ∂μ, ‖g u‖ ≤ C) →
      (∫ u, (g u : ℂ) * gaussianPhase ξ (rationalFutureValue r a u) ∂μ) =
        (∫ u, (g u : ℂ) ∂μ) * Complex.exp (-(ξ ^ 2 * rationalFutureVariance r a / 2 : ℝ)))
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (r : Fin n → RationalNoiseInterval) (a : Fin n → ℝ)
    (hr : ∀ j, s ≤ (r j).start) (ξ : ℝ)
    {g : TemperedJointLawSpace → ℝ} (hg : Measurable[jointRightPast μ s] g)
    {C : ℝ} (hC : ∀ᵐ u ∂μ, ‖g u‖ ≤ C) :
    (∫ u, (g u : ℂ) * gaussianPhase ξ (rationalFutureValue r a u) ∂μ) =
      (∫ u, (g u : ℂ) ∂μ) * Complex.exp (-(ξ ^ 2 * rationalFutureVariance r a / 2 : ℝ)) := by
  let t (k : ℕ) := s + 1 / ((k : ℝ) + 1)
  have hst (k : ℕ) : s < t k := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto t atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add s
  let r' (v : ℝ) (j : Fin n) := (r j).clipStart v
  have hg' (k : ℕ) : Measurable[jointCompletedPast μ (t k)] g :=
    hg.mono (iInf_le _ (⟨t k, hst k⟩ : Ioi s)) le_rfl
  have hEq (k : ℕ) :=
    h (t k) (hs.trans (hst k).le) n (r' (t k)) a (fun j => le_max_left _ _) ξ (hg' k) hC
  have hbase : AEMeasurable g μ := by
    obtain ⟨g₀, hg₀, hgg₀⟩ := jointCompletedPast_test_version (hg' 0)
    exact ((hg₀.mono (jointRawPast_le_ambient (t 0)) le_rfl).aemeasurable).congr hgg₀.symm
  have hv (u : TemperedJointLawSpace) : Continuous (fun v => rationalFutureValue (r' v) a u) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_clipStart_increment (r j) u.2.2)
  have hVar : Continuous (fun v => rationalFutureVariance (r' v) a) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_clipStart_covariance (r i) (r j))
  have hOrig : r' s = r := funext fun j => clipStart_eq_of_le (r j) (hr j)
  have hLeft : Tendsto (fun k => ∫ u, (g u : ℂ) * gaussianPhase ξ (rationalFutureValue (r' (t k)) a u) ∂μ)
      atTop (𝓝 (∫ u, (g u : ℂ) * gaussianPhase ξ (rationalFutureValue r a u) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => ((Complex.measurable_ofReal.comp_aemeasurable hbase).mul
        (((continuous_gaussianPhase ξ).comp (continuous_rationalFutureValue (r' (t k)) a)).measurable.aemeasurable)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro k
      filter_upwards [hC] with u hu
      simpa only [norm_mul, Complex.norm_real, norm_gaussianPhase, mul_one] using hu
    · exact ae_of_all _ fun u => by
        have hPoint := (continuous_const.mul ((continuous_gaussianPhase ξ).comp (hv u)) :
          Continuous (fun v => (g u : ℂ) * gaussianPhase ξ (rationalFutureValue (r' v) a u))).tendsto s
        simpa only [Function.comp_apply, hOrig] using hPoint.comp ht
  have hRight : Tendsto (fun k => (∫ u, (g u : ℂ) ∂μ) *
        Complex.exp (-(ξ ^ 2 * rationalFutureVariance (r' (t k)) a / 2 : ℝ))) atTop
      (𝓝 ((∫ u, (g u : ℂ) ∂μ) * Complex.exp (-(ξ ^ 2 * rationalFutureVariance r a / 2 : ℝ)))) := by
    have hCont : Continuous (fun v => (∫ u, (g u : ℂ) ∂μ) *
        Complex.exp (-(ξ ^ 2 * rationalFutureVariance (r' v) a / 2 : ℝ))) := by fun_prop
    simpa only [Function.comp_apply, hOrig] using (hCont.tendsto s).comp ht
  exact tendsto_nhds_unique hLeft (hRight.congr fun k => (hEq k).symm)

end SBM
