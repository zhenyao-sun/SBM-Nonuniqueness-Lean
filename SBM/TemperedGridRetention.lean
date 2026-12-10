import SBM.TemperedTentGridScreenLaw
import SBM.SelectionTentGridLimit
import SBM.SelectionProposalCommonExponent

open MeasureTheory Set Filter Topology ProbabilityTheory
open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionSampler
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionProposalPhysicalMoments

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
section Grid
variable {N : ℕ} [MeasurableSpace (FieldGrid (tentGridSize N))]
  [BorelSpace (FieldGrid (tentGridSize N))]

/-- The actual grid projection of each joint field law, including the limit. -/
noncomputable def temperedTentGridProbability (μ : ProbabilityMeasure TemperedJointLawSpace)
    (j : Fin 2) : ProbabilityMeasure (FieldGrid (tentGridSize N)) :=
  μ.map (continuous_temperedTentGrid N j).measurable.aemeasurable

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
theorem coe_temperedTentGridProbability (μ : ProbabilityMeasure TemperedJointLawSpace) (j : Fin 2) :
    (temperedTentGridProbability (N := N) μ j : Measure _) = temperedTentGridLaw μ N j := by
  rw [temperedTentGridLaw_eq_map]
  rfl

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
theorem tendsto_temperedTentGridProbability {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure TemperedJointLawSpace} {μ : ProbabilityMeasure TemperedJointLawSpace}
    (hμ : Tendsto μs l (𝓝 μ)) (j : Fin 2) :
    Tendsto (fun i => temperedTentGridProbability (N := N) (μs i) j) l
      (𝓝 (temperedTentGridProbability (N := N) μ j)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hμ
    (continuous_temperedTentGrid N j)

end Grid

variable [∀ N : ℕ, MeasurableSpace (FieldGrid (tentGridSize N))]
variable [∀ N : ℕ, BorelSpace (FieldGrid (tentGridSize N))]

set_option maxHeartbeats 1000000 in
/-- Actual weak convergence gives a positive retained-mass margin on
each fixed dyadic grid, using both exact proposal laws of the limit. -/
theorem HasTentPointwiseMildEquations.eventually_retained_actual_grid
    {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure TemperedJointLawSpace}
    {μ : ProbabilityMeasure TemperedJointLawSpace}
    {W : WhiteNoise (temperedLimitBasis (μ : Measure TemperedJointLawSpace))}
    (hMild : HasTentPointwiseMildEquations (μ : Measure TemperedJointLawSpace) W)
    (hμ : Tendsto μs l (𝓝 μ)) (j : Fin 2)
    (hInit : ∀ᵐ q ∂(μ : Measure TemperedJointLawSpace), ∀ x,
      (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample (μ : Measure TemperedJointLawSpace)
      ∂(μ : Measure TemperedJointLawSpace).completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (L : PhysicalBridgeDrivingLaw ν)
    {ell C b β : ℝ} (hell : ell ∈ Ioo (1 / 2 : ℝ) 1) (hC : 0 < C) (hb : 0 < b)
    (hβ : 0 ≤ β) (hβell : β < 4 - 2 * ell)
    (hEnv : PhysicalSingleProposalEnvelope ell C)
    (hLow : PhysicalProposalCompactLower ell) (hEarly : PhysicalProposalEarlyEnvelope ell C) :
    ∃ c₀ C₀ p K : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p ∧ 0 < K ∧
      ∀ N ≥ 3, ∃ hm : 0 < dyadicRadius N, ∃ hq : 0 < tentGridStrength N,
        let P := screenedKernel N hm hb hq c₀ C₀ ell
        let g := fun z => gridMass (dyadicRadius N)
          (gridAccepted (sampledProposal P (tentGridSize N)) (sampledLocation P (tentGridSize N))
            (tentGridSize N) (dyadicRadius N) β K z)
        ∀ᶠ i in l,
          let R := (temperedTentGridProbability (N := N) (μs i) j : Measure _).prod
            (uniformGrid (tentGridSize N))
          p / 8 ≤ (∫ z, g z ∂R) ∧ p / 4 ≤ R.real {z | p / 16 < g z} := by
  let ζ := (ell - 1 / 2) / 2
  have hζ : 0 < ζ := by dsimp [ζ]; linarith [hell.1]
  have hgap : 1 / 2 + ζ < ell := by dsimp [ζ]; linarith [hell.1]
  obtain ⟨tilt, htilt, A, hA, hPert⟩ :=
    exists_physical_gaussian_screen_perturbations L hell.2 hC hζ.le hgap hb hEarly
  let E := C * (∫ y, tent y) * Real.exp (A * tilt * (∫ y, tent y) + A * tilt / ζ)
  let D := (A * tilt) * Real.log 3
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (mul_nonneg hC.le (integral_nonneg tent_nonneg)) (Real.exp_nonneg _)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hA.le htilt.le) (Real.log_nonneg (by norm_num))
  let Q (N : ℕ) : Measure (FieldGrid (tentGridSize N)) :=
    (temperedTentGridProbability (N := N) μ j : Measure _)
  letI (N : ℕ) : IsProbabilityMeasure (Q N) := by dsimp [Q]; infer_instance
  have hf (N : ℕ) (_ : 3 ≤ N) : TentGridFieldLaw (Q N) := by
    change TentGridFieldLaw (N := N) (temperedTentGridProbability (N := N) μ j : Measure (FieldGrid (tentGridSize N)))
    rw [coe_temperedTentGridProbability]
    exact hMild.tentGrid_fieldLaw j hInit hNonneg
  have hs (N : ℕ) (hN : 3 ≤ N) : TentGridScreenLaw (Q N) ell b tilt E D := by
    change TentGridScreenLaw (N := N) (temperedTentGridProbability (N := N) μ j : Measure (FieldGrid (tentGridSize N))) ell b tilt E D
    rw [coe_temperedTentGridProbability]
    exact hMild.tentGrid_screenLaw j hInit hNonneg L
      (show 0 ≤ ell by linarith [hell.1]) hC.le hb htilt hA.le hζ hEnv (by omega) hPert
  obtain ⟨c₀, C₀, p, hc₀, hC₀, hp, hMarginal⟩ :=
    tent_grid_limiting_marginals_uniform L Q hf hell hC hEnv hLow hb htilt hE hD hs
  have hFixed (N : ℕ) (hN : 3 ≤ N) :=
    eventually_tent_grid_retained_mass_of_marginal (tendsto_temperedTentGridProbability (N := N) hμ j)
      L hN (hf N hN) hell hC hEnv hβ hβell hb hp (hMarginal N hN)
  refine ⟨c₀, C₀, p, tentGridPackingThreshold ell C β p, hc₀, hC₀, hp, (hFixed 3 le_rfl).1, ?_⟩
  intro N hN
  have hm : 0 < dyadicRadius N := Real.rpow_pos_of_pos (by norm_num) _
  have hq : 0 < tentGridStrength N := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  exact ⟨hm, hq, (hFixed N hN).2⟩

end SBM
