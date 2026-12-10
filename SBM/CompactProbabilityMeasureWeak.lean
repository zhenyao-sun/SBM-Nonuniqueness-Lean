import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Sequences

/-!
# Weak compactness of probability measures on a compact space

The Riesz–Markov argument follows the compact-space proof by Sébastien Gouëzel
(Copyright © 2025, Apache-2.0) in Mathlib's
[Prokhorov.lean](https://github.com/leanprover-community/mathlib4/blob/1877611411397a94d46fbc67adbb9c1a5a00ed36/Mathlib/MeasureTheory/Measure/Prokhorov.lean).
This version works directly with probability measures and the APIs of the project pin.
-/

open Filter Set Topology MeasureTheory BoundedContinuousFunction
open scoped CompactlySupported

namespace SBM

/-- On a compact Hausdorff Borel space, probability measures are weakly compact. -/
theorem compactSpace_probabilityMeasure_of_compactSpace {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompactSpace (ProbabilityMeasure X) := by
  constructor
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun U _ ↦ ?_
  have hlim (g : C_c(X, ℝ)) :
      ∃ a : ℝ, Tendsto (fun μ : ProbabilityMeasure X ↦ ∫ x, g x ∂(μ : Measure X))
        U (𝓝 a) := by
    let b := ‖mkOfCompact g.toContinuousMap‖
    have hr (μ : ProbabilityMeasure X) : (∫ x, g x ∂(μ : Measure X)) ∈ Icc (-b) b := by
      apply abs_le.mp
      have hh := norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
        (Eventually.of_forall fun x ↦ norm_coe_le_norm (mkOfCompact g.toContinuousMap) x)
      simpa [b, Real.norm_eq_abs] using hh
    let G := fun μ : ProbabilityMeasure X ↦ ∫ x, g x ∂(μ : Measure X)
    have hG : Icc (-b) b ∈ U.map G := by
      rw [Ultrafilter.mem_map]
      exact Eventually.of_forall hr
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map G) hG
    exact ⟨a, ha⟩
  choose Λ hΛ using hlim
  let L : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λ
      map_add' g h := by
        have heq (μ : ProbabilityMeasure X) :
            (∫ x, (g + h) x ∂(μ : Measure X)) =
              (∫ x, g x ∂(μ : Measure X)) + ∫ x, h x ∂(μ : Measure X) :=
          integral_add (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
            (h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport)
        exact tendsto_nhds_unique (hΛ (g + h)) (((hΛ g).add (hΛ h)).congr fun μ ↦ (heq μ).symm)
      map_smul' c g := by
        have heq (μ : ProbabilityMeasure X) :
            (∫ x, (c • g) x ∂(μ : Measure X)) = c • ∫ x, g x ∂(μ : Measure X) :=
          integral_smul c g
        exact tendsto_nhds_unique (hΛ (c • g)) (((hΛ g).const_smul c).congr fun μ ↦ (heq μ).symm)
      monotone' g h hgh :=
        le_of_tendsto_of_tendsto' (hΛ g) (hΛ h) fun μ ↦
          integral_mono (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
            (h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport) hgh }
  let one : C_c(X, ℝ) := ⟨ContinuousMap.const X 1, HasCompactSupport.of_compactSpace _⟩
  have hOne : L one = 1 := by
    refine tendsto_nhds_unique (hΛ one) ((tendsto_const_nhds (x := (1 : ℝ))).congr ?_)
    intro μ
    simp [one]
  let ρ := RealRMK.rieszMeasure L
  have hρle : ρ univ ≤ 1 := by
    have h := RealRMK.rieszMeasure_le_of_eq_one L (f := one)
      (fun x ↦ by simp [one]) isCompact_univ (fun x _ ↦ by simp [one])
    simpa only [ρ, hOne, ENNReal.ofReal_one] using h
  have hρreal : (ρ univ).toReal = 1 := by
    have h := RealRMK.integral_rieszMeasure L one
    rw [hOne] at h
    simpa [ρ, one, Measure.real_def] using h
  have hρ : ρ univ = 1 := by
    rw [← ENNReal.ofReal_toReal (hρle.trans_lt ENNReal.one_lt_top).ne, hρreal, ENNReal.ofReal_one]
  let μ : ProbabilityMeasure X := ⟨ρ, ⟨hρ⟩⟩
  refine ⟨μ, mem_univ _, ?_⟩
  change Tendsto id U (𝓝 μ)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let k : C_c(X, ℝ) := ⟨g.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
  have h : (∫ x, g x ∂(μ : Measure X)) = Λ k :=
    RealRMK.integral_rieszMeasure L k
  rw [h]
  exact hΛ k

end SBM
