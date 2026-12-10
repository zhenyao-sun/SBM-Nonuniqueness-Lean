import SBM.CanonicalSelectedSourceLaw
import SBM.RegularizedReplaySourceBudget

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base}
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

set_option maxHeartbeats 2000000 in
/-- The actual reference slot has the archived signed source variation
bound at every time up to its deterministic slot boundary. -/
theorem RegularizedCanonicalSlotAlignment.reference_slot_source_budget
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hm : 0 < m) (hD : 0 < D) (i : ℕ) (b : Bool) (hw₀ : ∀ y, 0 ≤ w y) :
    let s := sourceGridClock m i
    let S := regularizedDriftSource η (J.referenceControl i b) u
    ∀ᵐ ω ∂P, ∀ t ∈ Icc s (s + m),
      0 ≤ signValue b * (∫ r in s..t, ∫ x, S ω r x) ∧
      signValue b * (∫ r in s..t, ∫ x, S ω r x) ≤ m := by
  intro s S
  classical
  have hst : s ≤ s + m := le_add_of_nonneg_right hm.le
  have he : |signValue b| = 1 := by cases b <;> norm_num [signValue]
  filter_upwards [J.coordinate_initial i, J.occupation_formula i] with ω h₀ hForm
  let k := sourceBump m (X i ω) w
  let g (r : ℝ) := ∫ x, k x * regularizedCoeff η (u ω r x)
  let τ := sourceStopTime m s D (fun r => J.coordinate i r ω) g
  let a := signValue b * tilt D / Real.sqrt m
  let D' (r : ℝ) := if r ∈ Ioc s (s+m) ∧ r ≤ τ then clippedTiltDrift a (J.coordinate i r ω) else 0
  have hg : J.occupation i ω = g := funext hForm
  have hgI : IntervalIntegrable g volume s (s+m) := hg ▸ J.occupation_integrable i ω
  have hk₀ (x : ℝ) : 0 ≤ k x :=
    mul_nonneg (Real.rpow_nonneg hm.le _) (hw₀ _)
  by_cases hA : ω ∈ A i
  · have hS (r x : ℝ) : S ω r x = D' r * (k x * regularizedCoeff η (u ω r x)) := by
      change (if ω ∈ A i ∧ r ∈ Ioc s (s+m) ∧ r ≤ sourceStopTime m s D
        (fun t => J.coordinate i t ω) (J.occupation i ω) then
          clippedTiltDrift a (J.coordinate i r ω) * k x else 0) * regularizedCoeff η (u ω r x) = _
      rw [hg]
      simp only [hA, true_and, D', τ]
      split_ifs <;> ring
    have hRate (r : ℝ) : (∫ x, S ω r x) = D' r * g r := by
      simp only [hS, integral_const_mul, g]
    have hAbsRate (r : ℝ) : (∫ x, |S ω r x|) = |D' r| * g r := by
      simp only [hS, abs_mul (D' r), abs_of_nonneg
        (mul_nonneg (hk₀ _) (regularizedCoeff_nonneg _ _)), integral_const_mul, g]
    have hD'm : Measurable D' := by
      have hSet : MeasurableSet {r : ℝ | r ∈ Ioc s (s + m) ∧ r ≤ τ} :=
        measurableSet_Ioc.inter measurableSet_Iic
      have hM : Measurable (fun r => clippedTiltDrift a (J.coordinate i r ω)) := by
        unfold clippedTiltDrift
        exact measurable_const.div (measurable_const.max
          (measurable_const.add ((J.coordinate_continuous i ω).measurable.const_mul a)))
      exact hM.piecewise hSet measurable_const
    have hD'B (r : ℝ) : |D' r| ≤ 2 * |a| := by
      unfold D'
      split_ifs
      · exact abs_clippedTiltDrift_le _ _
      · simpa only [abs_zero] using mul_nonneg (by norm_num) (abs_nonneg a)
    have hg₀ (r : ℝ) : 0 ≤ g r :=
      integral_nonneg fun x => mul_nonneg (hk₀ x) (regularizedCoeff_nonneg _ _)
    have hRateI : IntegrableOn (fun r => |D' r| * g r) (Ioc s (s+m)) := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hgI
      apply (hi.const_mul (2 * |a|)).mono'
      · exact hD'm.abs.aestronglyMeasurable.mul hi.aestronglyMeasurable
      · exact ae_of_all _ fun r => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hg₀ r))]
          exact mul_le_mul_of_nonneg_right (hD'B r) (hg₀ r)
    have hVar : (∫ r in s..s+m, ∫ x, |S ω r x|) ≤ m := by
      have hj := regularized_replay_source_variation hm hD he hk₀
        (J.coordinate_continuous i ω).continuousOn h₀ (u ω) hgI
      have heq (r x : ℝ) : S ω r x = regularizedDriftSource η
          (stopControl (fun (_ : Unit) => τ)
            (clippedTiltControl s (s+m) a (fun t _ => J.coordinate i t ω) k))
          (fun _ : Unit => u ω) () r x := by
        rw [hS]
        unfold D' regularizedDriftSource stopControl clippedTiltControl
        by_cases hr : r ∈ Ioc s (s+m) <;> by_cases hτ : r ≤ τ <;> simp [hr, hτ] <;> ring
      simp_rw [heq]
      exact hj.2
    intro t ht
    have hSigned (r : ℝ) : signValue b * (D' r * g r) = |D' r| * g r := by
      have hden : 0 < max (1 / 2 : ℝ) (1 + a * J.coordinate i r ω) :=
        (by norm_num : 0 < (1 / 2 : ℝ)).trans_le (le_max_left _ _)
      unfold D'
      split_ifs
      · have haS : signValue b * clippedTiltDrift a (J.coordinate i r ω) =
            |clippedTiltDrift a (J.coordinate i r ω)| := by
          cases b
          · have ha' : a ≤ 0 := by
              change (-1 : ℝ) * tilt D / Real.sqrt m ≤ 0
              exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
                (by unfold tilt; positivity)) (Real.sqrt_nonneg _)
            have hd : clippedTiltDrift a (J.coordinate i r ω) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha' hden.le
            rw [abs_of_nonpos hd]
            simp [signValue]
          · have ha' : 0 ≤ a := by dsimp [a, signValue]; unfold tilt; positivity
            have hd : 0 ≤ clippedTiltDrift a (J.coordinate i r ω) := div_nonneg ha' hden.le
            rw [abs_of_nonneg hd]
            simp [signValue]
        rw [← mul_assoc, haS]
      · simp
    have heq : signValue b * (∫ r in s..t, ∫ x, S ω r x) =
        ∫ r in Ioc s t, |D' r| * g r := by
      simp only [hRate, intervalIntegral.integral_of_le ht.1]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ hSigned)
    rw [heq]
    refine ⟨integral_nonneg fun r => mul_nonneg (abs_nonneg _) (hg₀ r), ?_⟩
    exact (integral_mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_right ht.2) le_rfl) (ae_of_all _ fun r => mul_nonneg (abs_nonneg _) (hg₀ r))
        hRateI).trans (by simpa only [intervalIntegral.integral_of_le hst, hAbsRate] using hVar)
  · have hZero (r x : ℝ) : S ω r x = 0 := by
      change (if ω ∈ A i ∧ _ ∧ _ then _ else 0) * regularizedCoeff η (u ω r x) = 0
      rw [if_neg (fun h => hA h.1), zero_mul]
    intro t _
    simp only [hZero, integral_zero, intervalIntegral.integral_zero, mul_zero, le_refl, true_and]
    exact hm.le

end SBM
