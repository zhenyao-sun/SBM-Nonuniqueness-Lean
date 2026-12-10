import SBM.TemperedGridRetention
import SBM.TemperedLimitNonnegative
import SBM.RegularizationDiagonal

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionSampler
open SBM.SelectionProposalPhysicalMoments

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable [∀ N : ℕ, MeasurableSpace (FieldGrid (tentGridSize N))]
variable [∀ N : ℕ, BorelSpace (FieldGrid (tentGridSize N))]

/-- The grid of the canonical unforced field at the specified
regularization. It depends on neither a replay policy nor any signs. -/
noncomputable def canonicalRegularizedGridLaw (N : ℕ) {η : ℝ} (hη : 0 < η) :
    Measure (FieldGrid (tentGridSize N)) :=
  Measure.map (temperedPathTentGrid N ∘ canonicalTemperedReference hη) gaussianNoiseMeasure

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem actualGrid_eq_canonicalRegularizedGridLaw
    (μ : ProbabilityMeasure TemperedJointLawSpace) (j : Fin 2)
    (N : ℕ) {η : ℝ} (hη : 0 < η)
    (h : (μ : Measure TemperedJointLawSpace).map (temperedJointField j) =
      gaussianNoiseMeasure.map (canonicalTemperedReference hη)) :
    (temperedTentGridProbability (N := N) μ j : Measure (FieldGrid (tentGridSize N))) =
      canonicalRegularizedGridLaw N hη := by
  rw [coe_temperedTentGridProbability, temperedTentGridLaw_eq_map]
  change (μ : Measure TemperedJointLawSpace).map (temperedPathTentGrid N ∘ temperedJointField j) = _
  have hMap := (continuous_temperedPathTentGrid N).measurable
  rw [← Measure.map_map hMap (continuous_temperedJointField j).measurable, h]
  exact Measure.map_map hMap (canonicalTemperedReference_spec hη).1

set_option maxHeartbeats 1000000 in
/-- For every dyadic depth choose a sufficiently fine regularization
from one common reference subsequence. The margin applies to the
canonical unforced sampler law using the same screen and packing
constants at every depth. -/
theorem exists_canonical_retained_regularization_diagonal
    (ξ : ℕ → ℝ) (hξ : ∀ N, 0 < ξ N) (hξ₀ : Tendsto ξ atTop (𝓝 0))
    {D radius Rw : ℝ} (hD : 0 < D)
    (p₀ : ℕ → ProposalParameters) (β K₀ : ℝ)
    (hMesh : ∀ N, (p₀ N).mesh = dyadicRadius N)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hw : LipschitzWith Lw w) (hR : 0 ≤ radius)
    (hw₀ : ∀ y, radius < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) (hwNonneg : ∀ x, 0 ≤ w x)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν] (L : PhysicalBridgeDrivingLaw ν)
    {ell C b : ℝ} (hell : ell ∈ Ioo (1 / 2 : ℝ) 1) (hC : 0 < C) (hb : 0 < b)
    (hβ : 0 ≤ β) (hβell : β < 4 - 2 * ell)
    (hEnv : PhysicalSingleProposalEnvelope ell C)
    (hLow : PhysicalProposalCompactLower ell) (hEarly : PhysicalProposalEarlyEnvelope ell C) :
    ∃ c₀ C₀ p K : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p ∧ 0 < K ∧
      ∀ (δ : ℕ → ℝ), (∀ N, 0 < δ N) →
      ∃ (η : ℕ → ℝ) (hη : ∀ N, 0 < η N), Tendsto η atTop (𝓝 0) ∧
        (∀ N, η N < δ N) ∧
        ∀ N ≥ 3, ∃ hm : 0 < dyadicRadius N, ∃ hq : 0 < tentGridStrength N,
          let P := screenedKernel N hm hb hq c₀ C₀ ell
          let g := fun z => gridMass (dyadicRadius N)
            (gridAccepted (sampledProposal P (tentGridSize N)) (sampledLocation P (tentGridSize N))
              (tentGridSize N) (dyadicRadius N) β K z)
          let R := (canonicalRegularizedGridLaw N (hη N)).prod (uniformGrid (tentGridSize N))
          p / 8 ≤ (∫ z, g z ∂R) ∧ p / 4 ≤ R.real {z | p / 16 < g z} := by
  obtain ⟨laws, μ, σ, hσ, hWeak, hCanonical, hInit, hNonneg, _, _, W, _, hMild⟩ :=
    exists_tentDyadicTemperedNonnegativeMildLimit ξ hξ hξ₀ hD p₀ β K₀ hMesh
      hw hR hw₀ hunit hRw hwb hwNonneg (fun _ => 0)
      (fun N => canonicalReplayRectangleLower_zero (hξ N) N (p₀ N) β K₀ w hw.continuous.measurable hunit)
  obtain ⟨c₀, C₀, p, K, hc₀, hC₀, hp, hK, hRetain⟩ :=
    hMild.eventually_retained_actual_grid hWeak 0 (hInit 0) (hNonneg 0)
      L hell hC hb hβ hβell hEnv hLow hEarly
  let m (N : ℕ) := dyadicRadius N
  have hm (N : ℕ) : 0 < m N := Real.rpow_pos_of_pos (by norm_num) _
  have hq (N : ℕ) : 0 < tentGridStrength N := inv_pos.mpr (Real.sqrt_pos.mpr (hm N))
  let P (N : ℕ) := screenedKernel N (hm N) hb (hq N) c₀ C₀ ell
  let g (N : ℕ) := fun z => gridMass (m N)
    (gridAccepted (sampledProposal (P N) (tentGridSize N)) (sampledLocation (P N) (tentGridSize N))
      (tentGridSize N) (m N) β K z)
  let R (N k : ℕ) := (canonicalRegularizedGridLaw N (hξ (σ k))).prod (uniformGrid (tentGridSize N))
  let good (N k : ℕ) := 3 ≤ N →
    p / 8 ≤ (∫ z, g N z ∂R N k) ∧ p / 4 ≤ (R N k).real {z | p / 16 < g N z}
  have hGood (N : ℕ) : ∀ᶠ k in atTop, good N k := by
    by_cases hN : 3 ≤ N
    · obtain ⟨_, _, h⟩ := hRetain N hN
      filter_upwards [h] with k hk _
      change p / 8 ≤ (∫ z, g N z ∂R N k) ∧ p / 4 ≤ (R N k).real {z | p / 16 < g N z}
      have he := actualGrid_eq_canonicalRegularizedGridLaw (laws (σ k)) 0 N
        (hξ (σ k)) (hCanonical (σ k) 0)
      simpa only [Function.comp_apply, he] using hk
    · exact Eventually.of_forall fun k hn => (hN hn).elim
  refine ⟨c₀,C₀,p,K,hc₀,hC₀,hp,hK,?_⟩
  intro δ hδ
  have hξσ := hξ₀.comp hσ.tendsto_atTop
  obtain ⟨τ, _, hτ, hη₀⟩ := exists_strictMono_regularization_diagonal hξσ δ hδ good hGood
  let η (N : ℕ) := ξ (σ (τ N))
  refine ⟨η, fun N => hξ (σ (τ N)), hη₀, fun N => (hτ N).2,
    fun N hN => ⟨hm N, hq N, (hτ N).1 hN⟩⟩

end SBM
