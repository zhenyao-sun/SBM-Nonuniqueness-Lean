import SBM.RationalNoisePaths
import SBM.WhiteNoiseSpatialWeight

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A rational spatial white-noise coordinate is the Walsh process
of the corresponding spatial interval indicator. -/
theorem WhiteNoise.walshProcess_rationalSpatialCoordinate (W : WhiteNoise F)
    (B : Ω → BrownianCoordinatePathSpace) (hB : W.HasRationalSpatialNoisePaths B)
    (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    let R := rationalSpatialRectangle k 0 H le_rfl hH
    let e : ℝ → ℝ := R.spatial.indicator (fun _ => 1)
    ∃ N : PredictableL2 F, (∀ z, N.val z = if z.2.1 ∈ Ioc 0 H then e z.2.2 else 0) ∧
      ∀ t (ht : t ∈ Icc 0 H), W.walshProcess N t =ᵐ[P] fun ω => B ω k ⟨t, ht.1⟩ := by
  intro R e
  have he : Measurable e := measurable_const.indicator R.measurable_spatial
  have he₂ : MemLp e 2 volume :=
    memLp_indicator_const 2 R.measurable_spatial 1 (Or.inr R.finite_spatial.ne)
  let N : PredictableL2 F := PredictableL2.ofSpatialWeight le_rfl hH he he₂
  refine ⟨N, fun z => ?_, ?_⟩
  · simp only [N, PredictableL2.ofSpatialWeight, spatialWeightIntegrand, indicator_apply]
  intro t ht
  let r := rationalSpatialRectangle k 0 t le_rfl ht.1
  have hVal : (N.restrictTime t).val =ᵐ[noiseProductMeasure P]
      (univ ×ˢ r.region).indicator (fun _ => 1) := by
    apply ae_of_all
    intro z
    change (timeCut Ω t).indicator N.val z = _
    by_cases hz : z.2.1 ∈ Ioc 0 t
    · have hzH : z.2.1 ∈ Ioc 0 H := ⟨hz.1, hz.2.trans ht.2⟩
      have hTime : z ∈ timeCut Ω t := ⟨mem_univ _, hz, mem_univ _⟩
      by_cases hx : z.2.2 ∈ r.spatial
      · have hr : z ∈ univ ×ˢ r.region := ⟨mem_univ _, hz, hx⟩
        simp only [indicator_of_mem hTime, indicator_of_mem hr, N, PredictableL2.ofSpatialWeight,
          spatialWeightIntegrand, indicator_of_mem hzH, e, indicator_of_mem (show z.2.2 ∈ R.spatial from hx)]
      · have hr : z ∉ univ ×ˢ r.region := fun h => hx h.2.2
        simp only [indicator_of_mem hTime, indicator_of_notMem hr, N, PredictableL2.ofSpatialWeight,
          spatialWeightIntegrand, indicator_of_mem hzH, e, indicator_of_notMem (show z.2.2 ∉ R.spatial from hx)]
    · have hTime : z ∉ timeCut Ω t := fun h => hz h.2.1
      have hr : z ∉ univ ×ˢ r.region := fun h => hz h.2.1
      simp only [indicator_of_notMem hTime, indicator_of_notMem hr]
  have hIntegral := W.walshIntegral.elementary r univ (N.restrictTime t) MeasurableSet.univ hVal
  refine (W.walshProcess_ae_eq N t).trans ?_
  filter_upwards [hIntegral, hB.2.2.2 k 0 t le_rfl ht.1] with ω hw hω
  rw [hw, indicator_univ]
  change B ω k ⟨t, ht.1⟩ - B ω k ⟨0, mem_Ici.mpr le_rfl⟩ = W.value r ω at hω
  simpa only [hB.2.2.1 ω k, sub_zero] using hω.symm

end SBM
