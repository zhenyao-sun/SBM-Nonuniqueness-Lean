import SBM.TemperedLimitMartingale
import SBM.JointWeakMomentTests

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace SBM
local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

noncomputable def temperedLimitFiltration (μ : Measure TemperedJointLawSpace) :
    Filtration (Ici (0 : ℝ)) (inferInstance : MeasurableSpace (TemperedLimitSample μ)) :=
  ⟨fun t => (temperedLimitBasis μ).filtration t,
    fun _ _ h => (temperedLimitBasis μ).filtration.mono h, fun t => (temperedLimitBasis μ).filtration.le t⟩

set_option maxHeartbeats 1000000 in

/-- Continuous tests with locally uniform second moments pass tested
martingale increments to the weak joint limit. -/
theorem temperedLimit_martingale_of_weak_moments
    {P : ℕ → ProbabilityMeasure TemperedJointLawSpace} {μ : ProbabilityMeasure TemperedJointLawSpace}
    (hWeak : Tendsto P atTop (𝓝 μ)) (X : ℝ → TemperedJointLawSpace → ℝ)
    (hCont : ∀ t ≥ 0, Continuous (X t))
    (hAdapted : ∀ t ≥ 0, Measurable[(temperedLimitBasis (μ : Measure TemperedJointLawSpace)).filtration t] (X t))
    (hTime : ∀ q, ContinuousOn (fun t => X t q) (Ici (0 : ℝ)))
    (hMom : ∀ T ≥ 0, ∃ C, 0 ≤ C ∧ ∀ n t, t ∈ Icc 0 T →
      Integrable (fun q => X t q ^ 2) (P n : Measure TemperedJointLawSpace) ∧
        (∫ q, X t q ^ 2 ∂(P n : Measure TemperedJointLawSpace)) ≤ C)
    (hCyl : ∀ s > 0, ∀ t > s, ∀ (J : Finset (JointPastIndex s)) (G : BoundedContinuousFunction (J → ℝ) ℝ),
      Tendsto (fun n => ∫ q, G (J.restrict (jointPastObservations s q)) *
        (X t q - X s q) ∂(P n : Measure TemperedJointLawSpace)) atTop (𝓝 0)) :
    Martingale (fun t : Ici (0 : ℝ) => X t)
      (temperedLimitFiltration (μ : Measure TemperedJointLawSpace))
      (μ : Measure TemperedJointLawSpace).completion := by
  apply temperedLimit_martingale_of_cylinders (μ : Measure TemperedJointLawSpace) X
    (fun t ht => (hCont t ht).measurable) hAdapted (ae_of_all _ hTime)
  · intro T hT
    obtain ⟨C, hC, hB⟩ := hMom T hT
    refine TestedTimeMomentBound.of_integral_norm_pow (k := 2) (by decide) (B := C) hC ?_
    intro t ht
    simpa only [Real.norm_eq_abs, sq_abs] using
      nonnegative_moment_bound_at_weak_limit hWeak ((hCont t ht.1).pow 2)
        (fun _ => sq_nonneg _) (fun n => hB n t ht)
  · intro s hs t hst J G
    let g (q : TemperedJointLawSpace) := G (J.restrict (jointPastObservations s q))
    have hObs : Measurable[jointRawPast s] (jointPastObservations s) := Measurable.of_comap_le le_rfl
    have hRaw : Measurable[jointRawPast s] g := G.continuous.measurable.comp (J.measurable_restrict.comp hObs)
    have hG : Measurable[jointCompletedPast (μ : Measure TemperedJointLawSpace) s] g :=
      hRaw.mono (fun A hA => ⟨A, hA, Filter.EventuallyEq.rfl⟩) le_rfl
    have ht : 0 ≤ t := hs.le.trans hst.le
    obtain ⟨C, _, hB⟩ := hMom t ht
    have hBound (n : ℕ) :
        Integrable (fun q => (X t q - X s q) ^ 2) (P n : Measure TemperedJointLawSpace) ∧
          (∫ q, (X t q - X s q) ^ 2 ∂(P n : Measure TemperedJointLawSpace)) ≤ 4 * C := by
      obtain ⟨hIt, hBt⟩ := hB n t ⟨ht, le_rfl⟩
      obtain ⟨hIs, hBs⟩ := hB n s ⟨hs.le, hst.le⟩
      have hDom := (hIt.add hIs).const_mul (2 : ℝ)
      have hLe : ∀ q, (X t q - X s q) ^ 2 ≤ 2 * (X t q ^ 2 + X s q ^ 2) := by
        intro q
        nlinarith [sq_nonneg (X t q + X s q)]
      have hI := hDom.mono' (((hCont t ht).sub (hCont s hs.le)).pow 2).measurable.aestronglyMeasurable
        (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hLe q)
      refine ⟨hI, (integral_mono hI hDom hLe).trans ?_⟩
      rw [integral_const_mul]
      change 2 * (∫ q, X t q ^ 2 + X s q ^ 2 ∂(P n : Measure TemperedJointLawSpace)) ≤ 4 * C
      rw [integral_add hIt hIs]
      linarith
    exact jointCompletedPast_momentTest_eq_zero_at_weak_limit hWeak s ((hCont t ht).sub (hCont s hs.le))
      hBound (hCyl s hs t hst) hG (ae_of_all _ fun q => G.norm_coe_le_norm _)

end SBM
