import SBM.RegularizedReplayState
import SBM.RegularizedMoments

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A bounded multiplier of compact space-time support produces an
integrable source on a field with uniformly bounded second moments. -/
theorem integrable_regularizedSource_of_support {η : ℝ} (hη : 0 ≤ η)
    (control field : Field Ω)
    (hControl : Measurable (fun z : Ω × SpaceTime => control z.1 z.2.1 z.2.2))
    (hField : Measurable (fun z : Ω × SpaceTime => field z.1 z.2.1 z.2.2))
    {B M T A : ℝ} (hB : 0 ≤ B) (hBound : ∀ ω r y, |control ω r y| ≤ B)
    (hU : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => field ω p.1 p.2 ^ 2) P ∧
      (∫ ω, field ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → control ω r y = 0) :
    Integrable (fun z => regularizedDriftSource η control field z.1 z.2.1 z.2.2) (noiseProductMeasure P) ∧
      ∀ᵐ ω ∂P, Integrable (fun p => regularizedDriftSource η control field ω p.1 p.2) intensity := by
  let S : Set SpaceTime := Ioc 0 T ×ˢ Icc (-A) A
  let w : SpaceTime → ℝ := S.indicator (fun _ => 1)
  let b (z : Ω × SpaceTime) := regularizedDriftSource η control field z.1 z.2.1 z.2.2
  let energy (z : Ω × SpaceTime) := if z.2.1 ≤ T then 2 + field z.1 z.2.1 z.2.2 ^ 2 else 0
  have hM : 0 ≤ M := (integral_nonneg (fun ω => sq_nonneg (field ω T 0))).trans (hU (T, 0) le_rfl).2
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hw : Measurable w := measurable_const.indicator hS
  have hwi : Integrable w intensity := by
    rw [show w = S.indicator (fun _ => (1 : ℝ)) from rfl, integrable_indicator_iff hS]
    have hfin : intensity S < ∞ := by
      apply lt_of_le_of_lt (Measure.restrict_le_self S)
      change ((volume : Measure ℝ).prod volume) (Ioc 0 T ×ˢ Icc (-A) A) < ∞
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    letI : IsFiniteMeasure (intensity.restrict S) := ⟨by simpa using hfin⟩
    exact integrable_const _
  have he : Measurable energy := Measurable.ite (measurableSet_le measurable_snd.fst measurable_const)
    ((hField.pow_const 2).const_add 2) measurable_const
  have he₀ (z : Ω × SpaceTime) : 0 ≤ energy z := by unfold energy; split <;> positivity
  have heI (p : SpaceTime) : Integrable (fun ω => energy (ω, p)) P ∧
      (∫ ω, energy (ω, p) ∂P) ≤ 2 + M := by
    by_cases hp : p.1 ≤ T
    · have h := (hU p hp).1
      refine ⟨?_, ?_⟩
      · simpa only [energy, if_pos hp] using (integrable_const (2 : ℝ)).add h
      · simp only [energy, if_pos hp]
        rw [integral_add (integrable_const _) h]
        simpa using (hU p hp).2
    · simp only [energy, if_neg hp, integral_zero]
      exact ⟨integrable_zero Ω ℝ P, by positivity⟩
  have hProd := (integral_noise_weight_mul_le w hw (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) hwi
    energy he he₀ (fun p => (heI p).1) (fun p => (heI p).2)).1
  have hbm : Measurable b := hControl.mul ((Real.continuous_sqrt.measurable.comp
    ((hField.max measurable_const).add_const η)).sub_const _)
  have hI : Integrable b (noiseProductMeasure P) := by
    refine (hProd.const_mul B).mono' hbm.aestronglyMeasurable ?_
    have hp : ∀ᵐ z ∂noiseProductMeasure P, 0 < z.2.1 := by
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_lt measurable_const measurable_snd.fst)).2
      exact ae_of_all _ fun _ => ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ) |>.mono fun _ h => h.1
    filter_upwards [hp] with z hz
    by_cases hs : z.2 ∈ S
    · have hrt : z.2.1 ≤ T := hs.1.2
      have hσ : |regularizedCoeff η (field z.1 z.2.1 z.2.2)| ≤ 2 + field z.1 z.2.1 z.2.2 ^ 2 := by
        have hσq := regularizedCoeff_sq_le_abs hη (field z.1 z.2.1 z.2.2)
        nlinarith [sq_abs (regularizedCoeff η (field z.1 z.2.1 z.2.2)),
          sq_abs (field z.1 z.2.1 z.2.2), sq_nonneg (|field z.1 z.2.1 z.2.2| - 1 / 2),
          sq_nonneg (|regularizedCoeff η (field z.1 z.2.1 z.2.2)| - 1 / 2)]
      rw [Real.norm_eq_abs]
      change |control z.1 z.2.1 z.2.2 * regularizedCoeff η (field z.1 z.2.1 z.2.2)| ≤ _
      rw [abs_mul]
      simpa only [w, indicator_of_mem hs, energy, if_pos hrt, one_mul] using
        mul_le_mul (hBound z.1 z.2.1 z.2.2) hσ (abs_nonneg _) hB
    · have h0 := hSupp z.1 z.2.1 z.2.2 hz hs
      simp [b, regularizedDriftSource, h0, w, indicator_of_notMem hs]
  exact ⟨hI, (integrable_prod_iff hbm.aestronglyMeasurable).mp hI |>.1⟩

/-- A bounded replay control with compact space-time support has an
integrable source, jointly and for almost every sample. -/
theorem RegularizedReplayState.integrableSource_of_support {W : WhiteNoise F} {η : ℝ}
    (hη : 0 ≤ η) {d : BoundedPredictableField F} (U : RegularizedReplayState W η d)
    {T A : ℝ}
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → U.control ω r y = 0) :
    Integrable (fun z => regularizedDriftSource η U.control U.field z.1 z.2.1 z.2.2) (noiseProductMeasure P) ∧
      ∀ᵐ ω ∂P, Integrable (fun p => regularizedDriftSource η U.control U.field ω p.1 p.2) intensity := by
  obtain ⟨M, _, hU⟩ := U.moments T
  exact integrable_regularizedSource_of_support hη U.control U.field
    (U.control_predictable.mono F.predictable_le le_rfl) (U.field_predictable.mono F.predictable_le le_rfl)
    U.bound_nonneg U.control_bound hU hSupp

end SBM
