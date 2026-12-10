import SBM.GaussianConditionalCharacteristic

open MeasureTheory ProbabilityTheory Set Complex MeasurableSpace
open scoped ENNReal

namespace SBM

/-- A Gaussian characteristic function on every past event identifies
both the increment law and the increment's independence of that past. -/
theorem gaussian_law_indep_of_setIntegral_phase {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {Z : Ω → ℝ} (hZ : Measurable Z) {v : ℝ} (hv : 0 ≤ v)
    (hphase : ∀ (u : ℝ) (A : Set Ω), MeasurableSet[m] A →
      (∫ ω in A, gaussianPhase u (Z ω) ∂μ) =
        Complex.exp (-(u ^ 2 * v / 2 : ℝ)) * (μ.real A : ℂ)) :
    HasLaw Z (gaussianReal 0 v.toNNReal) μ ∧ Indep ((borel ℝ).comap Z) m μ := by
  have hmap (A : Set Ω) (hA : MeasurableSet[m] A) :
      (μ.restrict A).map Z = μ A • gaussianReal 0 v.toNNReal := by
    letI := (gaussianReal 0 v.toNNReal).smul_finite (measure_ne_top μ A)
    apply Measure.ext_of_charFun
    funext u
    let χ := BoundedContinuousFunction.innerProbChar u
    rw [charFun_eq_integral_innerProbChar, integral_map hZ.aemeasurable χ.continuous.aestronglyMeasurable]
    have hχ (x : ℝ) : χ x = gaussianPhase u x := by
      rw [BoundedContinuousFunction.innerProbChar_apply, gaussianPhase]
      rfl
    simp_rw [hχ]
    rw [hphase u A hA, charFun_apply_real, integral_smul_measure, ← charFun_apply_real,
      charFun_gaussianReal]
    simp only [ofReal_zero, mul_zero, Real.coe_toNNReal _ hv, measureReal_def,
      Complex.real_smul]
    rw [mul_comm _ ((μ A).toReal : ℂ)]
    congr 2
    push_cast
    ring
  have hLaw : HasLaw Z (gaussianReal 0 v.toNNReal) μ := by
    refine ⟨hZ.aemeasurable, ?_⟩
    simpa only [Measure.restrict_univ, measure_univ, one_smul] using
      hmap Set.univ (MeasurableSet.univ (m := m))
  refine ⟨hLaw, ?_⟩
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp hB
  have h := congrArg (fun ν : Measure ℝ => ν D) (hmap A hA)
  change ((μ.restrict A).map Z) D = (μ A • gaussianReal 0 v.toNNReal) D at h
  rw [Measure.map_apply hZ hD, Measure.restrict_apply' (hm A hA), Measure.smul_apply,
    smul_eq_mul, ← hLaw.map_eq, Measure.map_apply hZ hD, mul_comm] at h
  exact h

end SBM
