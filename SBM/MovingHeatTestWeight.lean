import SBM.MovingHeatTestKernel
import SBM.StoppedReplayTestIdentity

open Filter MeasureTheory Set
open scoped ENNReal

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate
open private ae_time_ne from SBM.RegularizedWeakMartingale

/-- A bounded moving test with common bounded spatial support has
finite square energy as a deterministic Walsh multiplier. -/
theorem integrable_sq_movingHeatTestMultiplier {f : ℝ → ℝ → ℝ}
    (hf : Measurable (fun p : SpaceTime => f p.1 p.2))
    {a t R B : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hB : ∀ r x, |f r x| ≤ B) (hR : ∀ r x, R < |x| → f r x = 0) :
    Integrable (fun p => movingHeatTestMultiplier f a t p ^ 2) intensity := by
  let U := (Ico a t ∩ Ioi 0) ×ˢ Icc (-R) R
  have hU : MeasurableSet U := (measurableSet_Ico.inter measurableSet_Ioi).prod measurableSet_Icc
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hFin : intensity U < ∞ := by
    rw [intensity_eq_prod, Measure.prod_prod]
    have hLeft : (volume : Measure ℝ) (Ico a t ∩ Ioi 0) < ∞ :=
      (measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ico])
    have hRight : (volume : Measure ℝ) (Icc (-R) R) < ∞ := by simp [Real.volume_Icc]
    exact ENNReal.mul_lt_top
      ((Measure.restrict_le_self (s := Ioi (0 : ℝ)) _).trans_lt hLeft) hRight
  letI : IsFiniteMeasure (intensity.restrict U) := ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hFin⟩
  have hI : Integrable (fun p : SpaceTime => f p.1 p.2 ^ 2) (intensity.restrict U) :=
    (integrable_const (B ^ 2)).mono' (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB _ _) 2)
  have he (p : SpaceTime) : movingHeatTestMultiplier f a t p ^ 2 =
      U.indicator (fun p => f p.1 p.2 ^ 2) p := by
    by_cases h : p.1 ∈ Ico a t ∩ Ioi 0
    · rw [movingHeatTestMultiplier, indicator_of_mem (show p ∈ _ ×ˢ (univ : Set ℝ) from
        ⟨h, mem_univ _⟩)]
      by_cases hx : p.2 ∈ Icc (-R) R
      · rw [indicator_of_mem (show p ∈ U from ⟨h, hx⟩)]
      · have hlt : R < |p.2| := lt_of_not_ge fun he => hx (abs_le.mp he)
        rw [hR _ _ hlt, zero_pow (by decide : (2 : ℕ) ≠ 0),
          indicator_of_notMem (show p ∉ U from fun hu => hx hu.2)]
    · rw [movingHeatTestMultiplier, indicator_of_notMem (show p ∉ _ ×ˢ (univ : Set ℝ) from fun hp => h hp.1),
        indicator_of_notMem (show p ∉ U from fun hu => h hu.1)]
      norm_num
  exact ((integrable_indicator_iff hU).2 hI).congr (ae_of_all _ fun p => (he p).symm)

/-- The moving source integral uses the same multiplier as the Walsh
integral. Only the two Lebesgue-null endpoint slices differ. -/
theorem moving_heat_test_source_primitive {f : ℝ → ℝ → ℝ}
    (hf : Measurable (fun p : SpaceTime => f p.1 p.2))
    {a t B : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hB : ∀ r x, |f r x| ≤ B)
    {S : SpaceTime → ℝ} (hS : Integrable S intensity) :
    (∫ p, movingHeatTestMultiplier f a t p * S p ∂intensity) =
      ∫ r in a..t, ∫ x, f r x * S (r, x) := by
  let J := Ioc a t ×ˢ (univ : Set ℝ)
  have hJ : MeasurableSet J := measurableSet_Ioc.prod MeasurableSet.univ
  have hProd : Integrable (fun p : SpaceTime => f p.1 p.2 * S p) intensity :=
    hS.bdd_mul hf.aestronglyMeasurable ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hB p.1 p.2⟩
  have hEq : (fun p => movingHeatTestMultiplier f a t p * S p) =ᵐ[intensity]
      J.indicator (fun p => f p.1 p.2 * S p) := by
    filter_upwards [ae_time_ne a, ae_time_ne t] with p hna hnt
    have h : p ∈ (Ico a t ∩ Ioi 0) ×ˢ (univ : Set ℝ) ↔ p ∈ J := by
      change ((a ≤ p.1 ∧ p.1 < t) ∧ 0 < p.1) ∧ p.2 ∈ univ ↔
        (a < p.1 ∧ p.1 ≤ t) ∧ p.2 ∈ univ
      exact ⟨fun h => ⟨⟨lt_of_le_of_ne h.1.1.1 hna.symm, h.1.1.2.le⟩, h.2⟩,
        fun h => ⟨⟨⟨h.1.1.le, lt_of_le_of_ne h.1.2 hnt⟩, ha.trans_lt h.1.1⟩, h.2⟩⟩
    unfold movingHeatTestMultiplier
    by_cases hp : p ∈ J
    · rw [indicator_of_mem (h.mpr hp), indicator_of_mem hp]
    · rw [indicator_of_notMem (fun hp' => hp (h.mp hp')), indicator_of_notMem hp, zero_mul]
  rw [integral_congr_ae hEq, integral_indicator hJ, intervalIntegral.integral_of_le hat]
  have hμ := intensity_restrict_interval (t := t) ha
  change (∫ p, f p.1 p.2 * S p ∂intensity.restrict J) = _
  have hi : Integrable (fun p : SpaceTime => f p.1 p.2 * S p) (intensity.restrict J) :=
    hProd.integrableOn (s := J)
  rw [show intensity.restrict J = (volume.restrict (Ioc a t)).prod volume from hμ] at hi ⊢
  exact integral_prod _ hi

end SBM
