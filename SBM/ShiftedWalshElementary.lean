import SBM.ShiftedRectangleValue

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- On an elementary predictable integrand, the shifted Walsh value
is the shifted rectangle value multiplied by the past event. -/
theorem WhiteNoise.shiftedWalshValue_elementary (W : WhiteNoise F) (k : PredictableL2 F)
    (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A) :
    W.shiftedWalshValue k (PredictableL2.elementary r A hA) =ᵐ[P]
      A.indicator (W.shiftedWalshValue k r.predictableIndicator) := by
  let g : PredictableL2 F := r.predictableIndicator
  have hg : g.val =ᵐ[noiseProductMeasure P] (univ ×ˢ r.region).indicator (fun _ => 1) := by
    refine ae_of_all _ fun z => ?_
    rcases z with ⟨ω, p⟩
    rw [show g.val (ω, p) = _ from Rectangle.predictableIndicator_val r ω p]
    have hmem : (ω, p) ∈ (univ : Set Ω) ×ˢ r.region ↔ p ∈ r.region :=
      ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    by_cases h : p ∈ r.region
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mp h)]
  have hW := W.walshIntegral.elementary r univ g MeasurableSet.univ hg
  have hE := W.walshIntegral.elementary r A (PredictableL2.elementary r A hA) hA
    (ae_of_all _ fun _ => rfl)
  filter_upwards [hW, hE] with ω hω he
  by_cases ha : ω ∈ A
  · rw [Set.indicator_of_mem ha, shiftedWalshValue, shiftedWalshValue, he,
      Set.indicator_of_mem ha, hω, Set.indicator_of_mem (Set.mem_univ ω)]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    change k.val (ω, p) * (A ×ˢ r.region).indicator (fun _ => 1) (ω, p) = k.val (ω, p) * g.val (ω, p)
    rw [show g.val (ω, p) = _ from Rectangle.predictableIndicator_val r ω p]
    have hmem : (ω, p) ∈ A ×ˢ r.region ↔ p ∈ r.region :=
      ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
    by_cases h : p ∈ r.region
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mp h)]
  · rw [Set.indicator_of_notMem ha, shiftedWalshValue, he, Set.indicator_of_notMem ha]
    have hzero : (fun p => k.val (ω, p) * (PredictableL2.elementary r A hA).val (ω, p)) = 0 := by
      ext p
      change k.val (ω, p) * (A ×ˢ r.region).indicator (fun _ => 1) (ω, p) = 0
      rw [Set.indicator_of_notMem (fun hp => ha hp.1), mul_zero]
    rw [hzero]
    simp

end SBM
