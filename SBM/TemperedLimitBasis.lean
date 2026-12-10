import SBM.JointRationalFutureLimit
import SBM.TemperedPathBorel
import SBM.GaussianConditionalLaw
import SBM.FiniteVectorIndependence

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable [MeasurableSpace TemperedJointLawSpace] [OpensMeasurableSpace TemperedJointLawSpace]

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The same joint path space equipped with the completion of the limiting law. -/
abbrev TemperedLimitSample (μ : Measure TemperedJointLawSpace) :=
  NullMeasurableSpace TemperedJointLawSpace μ

/-- The right-continuous joint past on the completed path space. -/
noncomputable def temperedLimitBasis (μ : Measure TemperedJointLawSpace) :
    StochasticBasis (TemperedLimitSample μ) μ.completion where
  filtration :=
    { seq := jointRightPast μ
      mono' := by
        intro s t hst
        apply le_iInf
        intro r
        exact iInf_le (fun q : Ioi s => jointCompletedPast μ q)
          ⟨r, hst.trans_lt r.property⟩
      le' := by
        intro s A hA
        obtain ⟨B, hB, hAB⟩ := jointRightPast_event_approx
          (lt_add_of_pos_right s zero_lt_one) hA
        exact ⟨B, jointRawPast_le_ambient _ B hB, hAB⟩ }
  complete₀ := fun A hA => jointRightPast_of_null 0 (A := A) hA
  rightContinuous := by
    intro t _ A hA
    change MeasurableSet[jointRightPast μ t] A
    rw [jointRightPast_rightContinuous μ t]
    exact MeasurableSpace.measurableSet_iInf.mpr fun s => hA s s.property

theorem jointRawPast_le_temperedLimitFiltration (μ : Measure TemperedJointLawSpace) (s : ℝ) :
    jointRawPast s ≤ (temperedLimitBasis μ).filtration s := by
  change jointRawPast s ≤ jointRightPast μ s
  apply le_iInf
  intro t A hA
  exact ⟨A, monotone_jointRawPast t.property.le A hA, EventuallyEq.rfl⟩

theorem measurable_temperedLimit_observations (μ : Measure TemperedJointLawSpace)
    (s : ℝ) (i : JointPastIndex s) :
    Measurable[(temperedLimitBasis μ).filtration s]
      (fun ω : TemperedLimitSample μ => jointPastObservations s ω i) := by
  have hRaw : Measurable[jointRawPast s] (jointPastObservations s) :=
    Measurable.of_comap_le le_rfl
  exact ((measurable_pi_apply i).comp hRaw).mono (jointRawPast_le_temperedLimitFiltration μ s) le_rfl

omit [OpensMeasurableSpace TemperedJointLawSpace] in
theorem measurePreserving_temperedLimitSample (μ : Measure TemperedJointLawSpace) :
    @MeasurePreserving (TemperedLimitSample μ) TemperedJointLawSpace inferInstance
      ‹MeasurableSpace TemperedJointLawSpace› id μ.completion μ := by
  have hm : @Measurable (TemperedLimitSample μ) TemperedJointLawSpace inferInstance
      ‹MeasurableSpace TemperedJointLawSpace› id := by
    intro A hA
    exact MeasurableSet.nullMeasurableSet (μ := μ) hA
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, Set.preimage_id, Measure.completion_apply]

/-- The limit rational rectangle coordinates have their exact Gaussian
laws and are independent of the right-continuous completed joint past. -/
theorem temperedLimit_rationalFutureLaw (μ : Measure TemperedJointLawSpace)
    [IsProbabilityMeasure μ] (s : ℝ) {n : ℕ} (r : Fin n → RationalNoiseInterval)
    (h : ∀ (a : Fin n → ℝ) (ξ : ℝ) {g : TemperedJointLawSpace → ℝ},
      Measurable[jointRightPast μ s] g →
      ∀ {C : ℝ}, (∀ᵐ q ∂μ, ‖g q‖ ≤ C) →
      (∫ q, (g q : ℂ) * gaussianPhase ξ (rationalFutureValue r a q) ∂μ) =
        (∫ q, (g q : ℂ) ∂μ) * Complex.exp (-(ξ ^ 2 * rationalFutureVariance r a / 2 : ℝ))) :
    (∀ a : Fin n → ℝ, HasLaw (rationalFutureValue r a)
      (gaussianReal 0 (rationalFutureVariance r a).toNNReal) μ.completion) ∧
    ProbabilityTheory.Indep
      ((inferInstance : MeasurableSpace (Fin n → ℝ)).comap
        (fun ω : TemperedLimitSample μ => fun j => (r j).increment ω.2.2))
      ((temperedLimitBasis μ).filtration s) μ.completion := by
  let I : TemperedLimitSample μ → TemperedJointLawSpace := id
  have hI := measurePreserving_temperedLimitSample μ
  letI : IsProbabilityMeasure μ.completion :=
    ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  have hLaw (a : Fin n → ℝ) :
      HasLaw (rationalFutureValue r a ∘ I) (gaussianReal 0 (rationalFutureVariance r a).toNNReal) μ.completion ∧
      ProbabilityTheory.Indep ((borel ℝ).comap (rationalFutureValue r a ∘ I))
        ((temperedLimitBasis μ).filtration s) μ.completion := by
    refine gaussian_law_indep_of_setIntegral_phase ((temperedLimitBasis μ).filtration.le s)
      ((continuous_rationalFutureValue r a).measurable.comp hI.measurable)
      (rectangleCovariance_quadratic_nonneg n (fun j => (r j).rectangle) a) ?_
    intro ξ A hA
    classical
    let g : TemperedJointLawSpace → ℝ := A.indicator (fun _ => 1)
    have hg : Measurable[jointRightPast μ s] g := measurable_const.indicator hA
    have hC : ∀ᵐ q ∂μ, ‖g q‖ ≤ 1 := ae_of_all _ fun q => by
      by_cases hq : q ∈ A
      · simp [g, hq]
      · simp [g, hq]
    have ha := h a ξ hg hC
    have hgAe : AEMeasurable g μ := by
      obtain ⟨g₀, hg₀, hgg₀⟩ := jointCompletedPast_test_version
        (hg.mono (iInf_le _ (⟨s + 1, lt_add_of_pos_right s zero_lt_one⟩ : Ioi s)) le_rfl)
      exact ((hg₀.mono (jointRawPast_le_ambient (s + 1)) le_rfl).aemeasurable).congr hgg₀.symm
    have hgm : AEMeasurable (fun q => (g q : ℂ)) μ :=
      Complex.measurable_ofReal.comp_aemeasurable hgAe
    have hφ : Measurable (fun q => gaussianPhase ξ (rationalFutureValue r a q)) := by
      have hh : Continuous (gaussianPhase ξ) := by unfold gaussianPhase; fun_prop
      exact (hh.comp (continuous_rationalFutureValue r a)).measurable
    have hA' := (temperedLimitBasis μ).filtration.le s A hA
    have hOne : (fun q : TemperedLimitSample μ => (g (I q) : ℂ)) =
        A.indicator (fun _ => (1 : ℂ)) := by
      funext q
      by_cases hq : q ∈ A <;> simp [g, I, hq]
    have hPhi : (fun q : TemperedLimitSample μ => (g (I q) : ℂ) * gaussianPhase ξ (rationalFutureValue r a (I q))) =
        A.indicator (fun q => gaussianPhase ξ (rationalFutureValue r a (I q))) := by
      funext q
      by_cases hq : q ∈ A <;> simp [g, I, hq]
    have hLeft := integral_map (μ := μ.completion) (φ := I) hI.measurable.aemeasurable
      (f := fun q => (g q : ℂ) * gaussianPhase ξ (rationalFutureValue r a q))
      (by rw [hI.map_eq]; exact (hgm.mul hφ.aemeasurable).aestronglyMeasurable)
    have hRight := integral_map (μ := μ.completion) (φ := I) hI.measurable.aemeasurable
      (f := fun q => (g q : ℂ)) (by rw [hI.map_eq]; exact hgm.aestronglyMeasurable)
    dsimp only at hLeft hRight
    rw [hI.map_eq, hPhi, integral_indicator hA'] at hLeft
    rw [hI.map_eq, hOne, integral_indicator hA', integral_const, Complex.real_smul, mul_one,
      measureReal_def, Measure.restrict_apply_univ, ← measureReal_def] at hRight
    change (∫ q in A, gaussianPhase ξ (rationalFutureValue r a (I q)) ∂μ.completion) = _
    rw [← hLeft, ha, hRight, mul_comm]
  refine ⟨fun a => (hLaw a).1, ?_⟩
  apply indep_finVector_of_linear ((temperedLimitBasis μ).filtration.le s)
  · exact measurable_pi_lambda _ fun j => ((r j).continuous_increment.comp
      (continuous_snd.comp continuous_snd)).measurable.comp hI.measurable
  · exact fun a => (hLaw a).2

end SBM
