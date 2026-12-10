import SBM.WhiteNoise

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SBM

private def coordinateRectangle (B : Set ℝ) (hB : MeasurableSet B)
    (hfin : volume B < ∞) (s t : ℝ≥0) (hst : s ≤ t) : Rectangle where
  start := s
  stop := t
  nonneg_start := s.property
  start_le_stop := hst
  spatial := B
  measurable_spatial := hB
  finite_spatial := hfin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

/-- The time process of white noise integrated over a spatial set. -/
def WhiteNoise.coordinate (W : WhiteNoise F) (B : Set ℝ) (hB : MeasurableSet B)
    (hfin : volume B < ∞) (t : ℝ≥0) : Ω → ℝ :=
  W.value (coordinateRectangle B hB hfin 0 t (zero_le t))

theorem WhiteNoise.measurable_coordinate (W : WhiteNoise F) (B : Set ℝ)
    (hB : MeasurableSet B) (hfin : volume B < ∞) (t : ℝ≥0) :
    Measurable[F.filtration (t : ℝ)] (W.coordinate B hB hfin t) :=
  W.adapted _

/-- A rectangle increment agrees almost surely with the difference of its two
spatial time coordinates. -/
theorem WhiteNoise.value_ae_eq_sub_coordinate (W : WhiteNoise F) (r : Rectangle) :
    W.value r =ᵐ[P] fun ω =>
      W.coordinate r.spatial r.measurable_spatial r.finite_spatial
        ⟨r.stop, r.nonneg_start.trans r.start_le_stop⟩ ω -
      W.coordinate r.spatial r.measurable_spatial r.finite_spatial
        ⟨r.start, r.nonneg_start⟩ ω := by
  let q := coordinateRectangle r.spatial r.measurable_spatial r.finite_spatial 0
    ⟨r.stop, r.nonneg_start.trans r.start_le_stop⟩ (zero_le _)
  have hsplit := W.value_split_time_ae q r.start r.nonneg_start r.start_le_stop
  filter_upwards [hsplit] with ω hω
  change W.coordinate r.spatial r.measurable_spatial r.finite_spatial
      ⟨r.stop, r.nonneg_start.trans r.start_le_stop⟩ ω =
    W.coordinate r.spatial r.measurable_spatial r.finite_spatial
      ⟨r.start, r.nonneg_start⟩ ω + W.value r ω at hω
  simp only [hω, add_sub_cancel_left]

/-- Increments of the time coordinate have the centered Gaussian law
with variance given by elapsed time times spatial Lebesgue measure. -/
theorem WhiteNoise.map_coordinate_increment (W : WhiteNoise F) (B : Set ℝ)
    (hB : MeasurableSet B) (hfin : volume B < ∞) (s t : ℝ≥0) (hst : s ≤ t) :
    Measure.map (fun ω => W.coordinate B hB hfin t ω - W.coordinate B hB hfin s ω) P =
      gaussianReal 0 (((t : ℝ) - s) * (volume B).toReal).toNNReal := by
  let q := coordinateRectangle B hB hfin s t hst
  have hinc : (fun ω => W.coordinate B hB hfin t ω - W.coordinate B hB hfin s ω)
      =ᵐ[P] W.value q := (W.value_ae_eq_sub_coordinate q).symm
  rw [Measure.map_congr hinc, W.map_value]
  have hcov : rectangleCovariance q q = ((t : ℝ) - s) * (volume B).toReal := by
    rw [rectangleCovariance, inter_self, q.intensity_region, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr q.start_le_stop)]
    rfl
  rw [hcov]

/-- Completeness of the initial sigma algebra makes adaptedness invariant
under almost-sure modification at a fixed nonnegative time. -/
theorem StochasticBasis.measurable_of_ae_eq {β : Type*} [MeasurableSpace β]
    (F : StochasticBasis Ω P) {t : ℝ} (ht : 0 ≤ t) {X Y : Ω → β}
    (hX : Measurable[F.filtration t] X) (hXY : X =ᵐ[P] Y) :
    Measurable[F.filtration t] Y := by
  intro S hS
  let N := {ω | X ω ≠ Y ω}
  have hN : P N = 0 := ae_iff.mp hXY
  let A := X ⁻¹' S
  let B := Y ⁻¹' S
  have hBA : B \ A ⊆ N := by
    intro ω hω h
    exact hω.2 (by simpa [A, B, ← h] using hω.1)
  have hAB : A \ B ⊆ N := by
    intro ω hω h
    exact hω.2 (by simpa [A, B, h] using hω.1)
  have hBAm : MeasurableSet[F.filtration t] (B \ A) :=
    F.filtration.mono ht _ (F.complete₀ _ (measure_mono_null hBA hN))
  have hABm : MeasurableSet[F.filtration t] (A \ B) :=
    F.filtration.mono ht _ (F.complete₀ _ (measure_mono_null hAB hN))
  have heq : B = (A \ (A \ B)) ∪ (B \ A) := by
    ext ω
    simp only [mem_union, mem_diff]
    tauto
  change MeasurableSet[F.filtration t] B
  rw [heq]
  exact ((hX hS).diff hABm).union hBAm

end SBM
