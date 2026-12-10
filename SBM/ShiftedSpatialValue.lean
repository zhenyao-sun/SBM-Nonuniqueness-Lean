import SBM.ShiftedWalshValue
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The adapted shifted Walsh coordinate of a deterministic spatial
weight, on the stated time horizon. -/
noncomputable def WhiteNoise.shiftedSpatialValue (W : WhiteNoise F) (k : PredictableL2 F)
    {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ} (hw : Measurable w) (hW : MemLp w 2 volume)
    (t : ℝ) : Ω → ℝ :=
  let g : PredictableL2 F := PredictableL2.ofSpatialWeight le_rfl hT hw hW
  W.walshProcess g t - k.crossEnergy g t

theorem WhiteNoise.shiftedSpatialValue_measurable (W : WhiteNoise F) (k : PredictableL2 F)
    {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ} (hw : Measurable w) (hW : MemLp w 2 volume)
    (t : ℝ) : Measurable[F.filtration t] (W.shiftedSpatialValue k hT hw hW t) := by
  let g : PredictableL2 F := PredictableL2.ofSpatialWeight le_rfl hT hw hW
  have h₁ := ((W.walshProcess_martingale g).1 t).measurable
  have h₂ := k.measurable_crossEnergy g t
  letI : MeasurableSpace Ω := F.filtration t
  exact h₁.sub h₂

/-- The scalar Gaussian increment characterization used to identify
the joint rectangle law. -/
def WhiteNoise.HasShiftedSpatialLaw (W : WhiteNoise F) (k : PredictableL2 F)
    (Q : Measure Ω) {T : ℝ} (hT : 0 ≤ T) : Prop :=
  ∀ {w : ℝ → ℝ} (hw : Measurable w) (hW : MemLp w 2 volume),
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      let Z := W.shiftedSpatialValue k hT hw hW t - W.shiftedSpatialValue k hT hw hW s
      HasLaw Z (gaussianReal 0 ((∫ y, w y ^ 2) * (t - s)).toNNReal) Q ∧
        Indep ((borel ℝ).comap Z) (F.filtration s) Q

theorem WhiteNoise.shiftedSpatialValue_increment_measurable (W : WhiteNoise F) (k : PredictableL2 F)
    {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ} (hw : Measurable w) (hW : MemLp w 2 volume)
    {s t : ℝ} (hst : s ≤ t) :
    Measurable[F.filtration t]
      (W.shiftedSpatialValue k hT hw hW t - W.shiftedSpatialValue k hT hw hW s) := by
  have hm := (W.shiftedSpatialValue_measurable k hT hw hW s).mono (F.filtration.mono hst) le_rfl
  have hmt := W.shiftedSpatialValue_measurable k hT hw hW t
  letI : MeasurableSpace Ω := F.filtration t
  exact hmt.sub hm

end SBM
