import SBM.ShiftedSpatialValue

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

noncomputable def Rectangle.spatialWeight (r : Rectangle) : ℝ → ℝ :=
  r.spatial.indicator (fun _ => 1)

theorem Rectangle.measurable_spatialWeight (r : Rectangle) : Measurable r.spatialWeight :=
  measurable_const.indicator r.measurable_spatial

theorem Rectangle.memLp_spatialWeight (r : Rectangle) : MemLp r.spatialWeight 2 volume :=
  memLp_indicator_const 2 r.measurable_spatial 1 (Or.inr r.finite_spatial.ne)

/-- The canonical predictable indicator of a deterministic rectangle. -/
noncomputable def Rectangle.predictableIndicator (r : Rectangle) : PredictableL2 F :=
  PredictableL2.ofSpatialWeight r.nonneg_start r.start_le_stop
    r.measurable_spatialWeight r.memLp_spatialWeight

theorem Rectangle.predictableIndicator_val (r : Rectangle) (ω : Ω) (z : SpaceTime) :
    (r.predictableIndicator : PredictableL2 F).val (ω, z) = r.region.indicator (fun _ => 1) z := by
  rcases z with ⟨t, x⟩
  change spatialWeightIntegrand r.spatialWeight r.start r.stop (t, x) = _
  by_cases h : t ∈ Ioc r.start r.stop <;> by_cases hx : x ∈ r.spatial <;>
    simp [spatialWeightIntegrand, Rectangle.spatialWeight, Rectangle.region, Set.indicator,
      Set.mem_prod, h, hx]

/-- The adapted rectangle value computed using the shifted spatial coordinate. -/
noncomputable def WhiteNoise.shiftedRectangleValue (W : WhiteNoise F) (k : PredictableL2 F)
    {T : ℝ} (hT : 0 ≤ T) (r : Rectangle) : Ω → ℝ :=
  W.shiftedSpatialValue k hT r.measurable_spatialWeight r.memLp_spatialWeight r.stop -
    W.shiftedSpatialValue k hT r.measurable_spatialWeight r.memLp_spatialWeight r.start

theorem WhiteNoise.shiftedRectangleValue_measurable (W : WhiteNoise F) (k : PredictableL2 F)
    {T : ℝ} (hT : 0 ≤ T) (r : Rectangle) :
    Measurable[F.filtration r.stop] (W.shiftedRectangleValue k hT r) :=
  W.shiftedSpatialValue_increment_measurable k hT _ _ r.start_le_stop

theorem WhiteNoise.shiftedRectangleValue_ae_eq (W : WhiteNoise F) (k : PredictableL2 F)
    {T : ℝ} (hT : 0 ≤ T) {r : Rectangle} (hr : r.stop ≤ T) :
    W.shiftedRectangleValue k hT r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator := by
  exact (W.shiftedWalshValue_spatialWeight_ae_eq k r.nonneg_start r.start_le_stop hr
    r.measurable_spatialWeight r.memLp_spatialWeight).symm

end SBM
