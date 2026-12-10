import SBM.TemperedLimitTestedDrift
import SBM.TemperedLimitMartingale
import SBM.JointWeakMomentTests
import SBM.TestedFourthMoment

open MeasureTheory Set Filter Topology

namespace SBM

attribute [local irreducible] TemperedPathSpace.testedValue testedPathDrift
local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

noncomputable def testedDriftMartingale (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) (φ ψ : ℝ → ℝ) (initial : ℝ) : Prop :=
  let F : Filtration (Ici (0 : ℝ)) (inferInstance : MeasurableSpace (TemperedLimitSample μ)) :=
    ⟨fun t => (temperedLimitBasis μ).filtration t,
      fun _ _ h => (temperedLimitBasis μ).filtration.mono h, fun t => (temperedLimitBasis μ).filtration.le t⟩
  Martingale (fun (t : Ici (0 : ℝ)) (q : TemperedLimitSample μ) =>
    testedPathDrift φ ψ initial t (temperedJointField j q)) F μ.completion

set_option maxHeartbeats 800000 in
/-- Uniform tested moments and the asymptotically exact prelimit drift
identities give a true tested martingale under the weak joint law. -/
theorem testedPathDrift_martingale_at_weak_limit
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {μ : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 μ)) (j : Fin 2) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (initial : ℝ)
    (hFourth : ∀ T ≥ 0, ∃ C, 0 ≤ C ∧ ∀ n t, t ∈ Icc 0 T →
      let D (q : TemperedJointLawSpace) := testedPathDrift φ ψ initial t (temperedJointField j q)
      Integrable (fun q => D q ^ 4) (P n : Measure TemperedJointLawSpace) ∧
        (∫ q, D q ^ 4 ∂(P n : Measure TemperedJointLawSpace)) ≤ C)
    (hCyl : ∀ s > 0, ∀ t > s, ∀ (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      Tendsto (fun n => ∫ q, G (J.restrict (jointPastObservations s q)) *
        (testedPathDrift φ ψ initial t (temperedJointField j q) -
          testedPathDrift φ ψ initial s (temperedJointField j q)) ∂(P n : Measure TemperedJointLawSpace))
        atTop (𝓝 0)) :
    testedDriftMartingale (μ : Measure TemperedJointLawSpace) j φ ψ initial := by
  let D (t : ℝ) (q : TemperedJointLawSpace) := testedPathDrift φ ψ initial t (temperedJointField j q)
  have hCont (t : ℝ) : Continuous (D t) :=
    (continuous_testedPathDrift hφ hφc hψ hψc initial t).comp (continuous_temperedJointField j)
  have hAdapted (t : ℝ) (ht : 0 ≤ t) :
      Measurable[(temperedLimitBasis (μ : Measure TemperedJointLawSpace)).filtration t] (D t) :=
    measurable_temperedLimit_testedDrift (μ : Measure TemperedJointLawSpace)
      j φ ψ hφ.measurable hψ.measurable initial t ht
  unfold testedDriftMartingale
  apply temperedLimit_martingale_of_cylinders (μ : Measure TemperedJointLawSpace) D
    (fun t _ => (hCont t).measurable) hAdapted
  · apply ae_of_all
    intro q
    exact continuousOn_testedPathDrift_time hφ hφc hψ hψc initial (temperedJointField j q)
  · intro T hT
    obtain ⟨C, hC, hMom⟩ := hFourth T hT
    refine TestedTimeMomentBound.of_integral_norm_pow (k := 2) (by decide) (B := 1 + C) (by linarith) ?_
    intro t ht
    have h4 := nonnegative_moment_bound_at_weak_limit hWeak ((hCont t).pow 4)
      (fun _ => by positivity) (fun n => hMom n t ht)
    simpa only [Real.norm_eq_abs, sq_abs] using
      secondMoment_of_fourthMoment (hCont t).measurable h4
  · intro s hs t hst J G
    let g (q : TemperedJointLawSpace) := G (J.restrict (jointPastObservations s q))
    have hObs : Measurable[jointRawPast s] (jointPastObservations s) := Measurable.of_comap_le le_rfl
    have hRaw : Measurable[jointRawPast s] g := G.continuous.measurable.comp (J.measurable_restrict.comp hObs)
    have hG : Measurable[jointCompletedPast (μ : Measure TemperedJointLawSpace) s] g :=
      hRaw.mono (fun A hA => ⟨A, hA, Filter.EventuallyEq.rfl⟩) le_rfl
    obtain ⟨C, hC, hMom⟩ := hFourth t (hs.le.trans hst.le)
    have hS : s ∈ Icc 0 t := ⟨hs.le, hst.le⟩
    have hT : t ∈ Icc 0 t := ⟨hs.le.trans hst.le, le_rfl⟩
    have hBound (n : ℕ) :
        Integrable (fun q => (D t q - D s q) ^ 2) (P n : Measure TemperedJointLawSpace) ∧
          (∫ q, (D t q - D s q) ^ 2 ∂(P n : Measure TemperedJointLawSpace)) ≤ 1 + 8 * (C + C) := by
      have hNeg : Integrable (fun q => (-D s q) ^ 4) (P n : Measure TemperedJointLawSpace) ∧
          (∫ q, (-D s q) ^ 4 ∂(P n : Measure TemperedJointLawSpace)) ≤ C := by
        simpa only [show ∀ x : ℝ, (-x) ^ 4 = x ^ 4 from fun x => by ring] using hMom n s hS
      have h4 := fourthMoment_add (hCont t).measurable (hCont s).measurable.neg (hMom n t hT) hNeg
      simpa only [sub_eq_add_neg] using
        secondMoment_of_fourthMoment ((hCont t).sub (hCont s)).measurable (by simpa only [sub_eq_add_neg] using h4)
    exact jointCompletedPast_momentTest_eq_zero_at_weak_limit hWeak s ((hCont t).sub (hCont s)) hBound
      (hCyl s hs t hst) hG (ae_of_all _ fun q => G.norm_coe_le_norm _)

end SBM
