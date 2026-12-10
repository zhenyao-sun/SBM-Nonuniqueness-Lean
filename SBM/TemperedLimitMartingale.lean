import SBM.TemperedLimitBasis
import SBM.TemperedCompensatorRightLimit
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable [MeasurableSpace TemperedJointLawSpace] [OpensMeasurableSpace TemperedJointLawSpace]

/-- Upgrade the tested cylinder identities at positive times to a
martingale on the completed right-continuous joint limit basis. -/
theorem temperedLimit_martingale_of_cylinders
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (X : ℝ → TemperedJointLawSpace → ℝ)
    (hM : ∀ t ≥ 0, Measurable (X t))
    (hAdapted : ∀ t ≥ 0, Measurable[(temperedLimitBasis μ).filtration t] (X t))
    (hCont : ∀ᵐ q ∂μ, ContinuousOn (fun t => X t q) (Ici (0 : ℝ)))
    (hMom : ∀ T ≥ 0, TestedTimeMomentBound μ 2 T X)
    (h : ∀ s > 0, ∀ t > s, ∀ (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      ∫ q, G (J.restrict (jointPastObservations s q)) * (X t q - X s q) ∂μ = 0) :
    let F : Filtration (Ici (0 : ℝ)) (inferInstance : MeasurableSpace (TemperedLimitSample μ)) :=
      ⟨fun t => (temperedLimitBasis μ).filtration t, fun _ _ h => (temperedLimitBasis μ).filtration.mono h,
        fun t => (temperedLimitBasis μ).filtration.le t⟩
    Martingale (fun t : Ici (0 : ℝ) => X t) F μ.completion := by
  intro F
  letI : IsProbabilityMeasure μ.completion :=
    ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let I : TemperedLimitSample μ → TemperedJointLawSpace := id
  have hI := measurePreserving_temperedLimitSample μ
  have hXM (t : Ici (0 : ℝ)) : Integrable (X t) μ := by
    obtain ⟨C, hC⟩ := hMom t t.property
    have h₂ : MemLp (X t) 2 μ :=
      ⟨(hM t t.property).aestronglyMeasurable, (hC t ⟨t.property, le_rfl⟩).trans_lt ENNReal.coe_lt_top⟩
    exact h₂.integrable (by norm_num)
  have hInt (t : Ici (0 : ℝ)) : Integrable (X t) μ.completion :=
    hI.integrable_comp_of_integrable (hXM t)
  have hStrong (t : Ici (0 : ℝ)) : StronglyMeasurable[F t] (X t) :=
    (hAdapted t t.property).stronglyMeasurable
  refine ⟨fun t => hStrong t, ?_⟩
  intro s t hst
  have hsT : (s : ℝ) ∈ Icc 0 (t : ℝ) := ⟨s.property, hst⟩
  have htT : (t : ℝ) ∈ Icc 0 (t : ℝ) := ⟨t.property, le_rfl⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hInt t)
  · intro A hA hFin
    exact (hInt s).integrableOn
  · intro A hA hFin
    by_cases he : s = t
    · rw [he]
    have hlt : (s : ℝ) < t := lt_of_le_of_ne hst (fun e => he (Subtype.ext e))
    classical
    let g : TemperedJointLawSpace → ℝ := A.indicator (fun _ => 1)
    have hg : Measurable[jointRightPast μ s] g := measurable_const.indicator hA
    have hB : ∀ᵐ q ∂μ, ‖g q‖ ≤ 1 := ae_of_all _ fun q => by
      by_cases hq : q ∈ A <;> simp [g, hq]
    have hz : ∫ q, g q * (X t q - X s q) ∂μ = 0 :=
      integral_increment_eq_zero_of_rightPast_of_intermediate_cylinders hsT htT hlt
        (fun a ha => (hM a ha.1).aestronglyMeasurable)
        (hCont.mono fun _ hq => hq.mono (fun _ ha => ha.1)) (hMom t t.property)
        (fun r hr => h r (s.property.trans_lt hr.1) t hr.2) hg hB
    have hgAe : AEMeasurable g μ := by
      obtain ⟨g₀, hg₀, hgg₀⟩ := jointCompletedPast_test_version
        (hg.mono (iInf_le _ (⟨(s : ℝ) + 1, mem_Ioi.mpr (lt_add_of_pos_right _ zero_lt_one)⟩ : Ioi (s : ℝ))) le_rfl)
      exact ((hg₀.mono (jointRawPast_le_ambient _) le_rfl).aemeasurable).congr hgg₀.symm
    have hMap := integral_map (μ := μ.completion) (φ := I) hI.measurable.aemeasurable
      (f := fun q => g q * (X t q - X s q))
      (by rw [hI.map_eq]; exact (hgAe.mul ((hM t t.property).sub (hM s s.property)).aemeasurable).aestronglyMeasurable)
    dsimp only at hMap
    have hgEq : (fun q : TemperedLimitSample μ => g (I q) * (X t (I q) - X s (I q))) =
        A.indicator (fun q => X t q - X s q) := by
      funext q
      by_cases hq : q ∈ A <;> simp [g, I, hq]
    rw [hI.map_eq, hgEq, integral_indicator (F.le s A hA), hz] at hMap
    have htI : IntegrableOn (fun q : TemperedLimitSample μ => X t q) A μ.completion := (hInt t).integrableOn
    have hsI : IntegrableOn (fun q : TemperedLimitSample μ => X s q) A μ.completion := (hInt s).integrableOn
    rw [integral_sub htI hsI] at hMap
    exact (sub_eq_zero.mp hMap.symm).symm
  · exact (hStrong s).aestronglyMeasurable

end SBM
