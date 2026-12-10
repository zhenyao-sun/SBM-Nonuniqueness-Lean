import SBM.RegularizedEquation
import SBM.Duhamel

open MeasureTheory Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

/-- A deterministic Borel field on nonnegative time, extended by zero,
is predictable. -/
theorem StochasticBasis.predictable_deterministic (F : StochasticBasis Ω P)
    (a : SpaceTime → ℝ) (ha : Measurable a) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => if 0 ≤ z.2.1 then a z.2 else 0) := by
  classical
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  intro B hB
  let B₀ := (fun x : ℝ => a (0, x)) ⁻¹' B
  have hB₀ : MeasurableSet B₀ := (ha.comp (measurable_const.prodMk measurable_id)) hB
  let Pos : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ a ⁻¹' B}
  let Zero : Set (Ω × SpaceTime) := univ ×ˢ ({0} ×ˢ B₀)
  let N : Set (Ω × SpaceTime) := {z | 0 ≤ z.2.1}
  have hPos : MeasurableSet Pos := F.predictable_spaceTime (ha hB)
  have hZero : MeasurableSet Zero :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨univ, B₀, MeasurableSet.univ, hB₀, rfl⟩)
  have hN : MeasurableSet N := by
    have heq : N =
        {z | 0 < z.2.1 ∧ z.2 ∈ (univ : Set SpaceTime)} ∪
          ((univ : Set Ω) ×ˢ ({0} ×ˢ (univ : Set ℝ))) := by
      ext z
      simp [N, le_iff_lt_or_eq, eq_comm]
    rw [heq]
    exact (F.predictable_spaceTime MeasurableSet.univ).union
      (MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨univ, univ, MeasurableSet.univ, MeasurableSet.univ, rfl⟩))
  have heq : (fun z : Ω × SpaceTime => if 0 ≤ z.2.1 then a z.2 else 0) ⁻¹' B =
      (Pos ∪ Zero) ∪ (if (0 : ℝ) ∈ B then Nᶜ else ∅) := by
    ext z
    rcases lt_trichotomy z.2.1 0 with h | h | h
    · simp [Pos, Zero, N, not_le_of_gt h, not_lt_of_gt h, h.ne]
    · have hz : (0, z.2.2) = z.2 := by ext <;> simp [h]
      simp [Pos, Zero, B₀, N, h, hz]
    · simp [Pos, Zero, N, h.le, h, h.ne']
  rw [heq]
  apply (hPos.union hZero).union
  split
  · exact hN.compl
  · exact MeasurableSet.empty

/-- The bounded deterministic free heat evolution as a predictable field. -/
noncomputable def BoundedPredictableField.freeHeat [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (hf : Measurable f) {R : ℝ} (hR : ∀ x, |f x| ≤ R) :
    BoundedPredictableField F where
  val := fun _ t x => if 0 ≤ t then heatFlow f t x else 0
  predictable := F.predictable_deterministic _ (measurable_heatFlow_pair hf)
  squareIntegrable := fun p => memLp_const (if 0 ≤ p.1 then heatFlow f p.1 p.2 else 0)
  bounded := ⟨R, fun p => by
    rw [Lp.norm_toLp, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one, toReal_enorm, Real.norm_eq_abs]
    split
    · exact abs_heatFlow_le hf hR p.1 p.2
    · simpa using (abs_nonneg (f 0)).trans (hR 0)⟩

/-- For the initial tent, every positive coefficient regularization has a
local jointly predictable mild solution with bounded pointwise second
moments on the supplied white-noise basis. -/
theorem WhiteNoise.exists_local_regularized_tent [IsProbabilityMeasure P]
    (W : WhiteNoise F) {η : ℝ} (hη : 0 < η) :
    ∃ T > 0, ∃ u : BoundedPredictableField F,
      (∀ ω x, u.val ω 0 x = tent x) ∧
      ∀ t ∈ Ioc 0 T, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u.val t x ∧
        ∀ᵐ ω ∂P, u.val ω t x = heatFlow tent t x + W.walshIntegral.integral g ω := by
  let d : BoundedPredictableField F := BoundedPredictableField.freeHeat tent
    continuous_tent.measurable (R := 1) (fun x => by
      rw [abs_of_nonneg (tent_nonneg x)]
      exact tent_le_one x)
  obtain ⟨T, hT, u, hin, hout⟩ := W.exists_local_regularized_mild hη d
  refine ⟨T, hT, u, ?_, ?_⟩
  · intro ω x
    simpa [d, BoundedPredictableField.freeHeat, heatFlow] using hout (0, x) (by simp) ω
  · intro t ht x
    obtain ⟨g, hg, hEq⟩ := hin (t, x) ht
    exact ⟨g, hg, by simpa [d, BoundedPredictableField.freeHeat, ht.1.le] using hEq⟩

end SBM
