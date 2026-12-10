import SBM.PhysicalBridgePathOrderedMoments
import SBM.FinitePointSourceHeatGlobalUpper
import SBM.FinitePointSourceHeatLargeTimeLower

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SBM

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (W : PhysicalBridgeDrivingLaw μ)

/-- The actual finite point-source killing potential has all ordered
moments on the affine Brownian bridge, also at a zero starting time. -/
theorem physicalBridgePath_finitePointSource_moments {q a s : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (has : a < s) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    (y x : ℝ) :
    HeatBridgeOrderedMoments μ (physicalBridgePath W a s y x) (-v) a s y x := by
  have hs := ha.trans_lt has
  let D := q / Real.sqrt (2 * Real.pi)
  have hi : IntegrableOn (fun r : ℝ => D * (Real.sqrt r)⁻¹) (Ioo a s) :=
    ((integrableOn_invSqrt_pos hs.le).mono_set (Ioo_subset_Ioo_left ha)).const_mul _
  exact heatBridgeOrderedMoments_physicalBridgePath W hv.1.neg has hi (fun r hr z => by
    simpa only [Pi.neg_apply, abs_neg, div_eq_mul_inv] using
      finitePointSource_potential_abs_bound hq (ha.trans_lt hr.1) hv z) y x

/-- The stationary positive bonus has ordered moments on the same
physical bridge on each slab based at positive time. -/
theorem physicalBridgePath_stationaryBonus_moments {F : ℝ → ℝ}
    (hF : Measurable F) {B a s : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B)
    (ha : 0 < a) (has : a < s) (y x : ℝ) :
    HeatBridgeOrderedMoments μ (physicalBridgePath W a s y x)
      (fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1) a s y x := by
  have hM : Measurable (fun p : ℝ × ℝ => (B - F (p.2 / Real.sqrt p.1)) / p.1) :=
    (measurable_const.sub (hF.comp
      (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst)))).div measurable_fst
  have hB : 0 ≤ B := ((hFB 0).1).trans (hFB 0).2
  exact heatBridgeOrderedMoments_physicalBridgePath W hM has
    (b := fun _ => B / a) (integrableOn_const (by simp)) (fun r hr z => by
      have hr' := ha.trans hr.1
      have hF := hFB (z / Real.sqrt r)
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hF.2) hr'.le)]
      exact (div_le_div_of_nonneg_right (sub_le_self _ hF.1) hr'.le).trans
        (div_le_div_of_nonneg_left hB ha hr.1.le)) y x

include W in
/-- Both archived global upper bounds for the actual finite-source
point-mass kernel, with their exact principal exponent. -/
theorem exists_finitePointSourceKilledHeatKernel_global_upper_of_drivingLaw
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∃ C > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        (∀ {b s : ℝ}, 0 < s → 0 ≤ b → b ≤ s / 2 → ∀ y z,
          finitePointSourceKilledHeatKernel v b s y z ≤ C / Real.sqrt s *
            min 1 (((b + (q ^ 2)⁻¹ + y ^ 2) / s) ^ ell)) ∧
        (∀ {s : ℝ}, 0 < s → ∀ z, finitePointSourceKilledHeatKernel v 0 s 0 z ≤
          C / Real.sqrt s * min 1 ((q ^ 2 * s) ^ (-ell)) *
            Real.exp (-(1 / 3) * z ^ 2 / s)) := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hN, C, hC, h⟩ :=
    exists_finitePointSourceKilledHeatKernel_global_upper_of_bridgeMoments hd hd' Ω
  refine ⟨B, hB, F, hF, hFB, ell, hell, hN, C, hC, fun q hq v hv => h q hq hv ?_⟩
  intro a s ha has y z
  have ha' : 0 < a := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le ha
  exact ⟨μ, inferInstance, physicalBridgePath W a s y z,
    fun ω => (continuous_physicalBridgePath W a s y z ω).measurable,
    physicalBridgePath_finitePointSource_moments W hq.le ha'.le has hv y z,
    physicalBridgePath_stationaryBonus_moments W hF.measurable hFB ha' has y z⟩

include W in
/-- The archived compact centered lower bound for the actual finite
point-source kernel, including the early interval based at zero. -/
theorem exists_finitePointSourceKilledHeatKernel_largeTime_lower_of_drivingLaw
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {s x : ℝ}, 4 ≤ q ^ 2 * s → |x| ≤ R * Real.sqrt s →
          c / Real.sqrt s * (q ^ 2 * s) ^ (-ell) ≤ finitePointSourceKilledHeatKernel v 0 s 0 x := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hN, h⟩ :=
    exists_finitePointSourceKilledHeatKernel_largeTime_lower_of_bridgeMoments hd hd' Ω
  refine ⟨B, hB, F, hF, hFB, ell, hell, hN, fun R => ?_⟩
  obtain ⟨c, hc, hl⟩ := h R
  refine ⟨c, hc, ?_⟩
  intro q hq v hv s x hs hx
  have hQ := sq_pos_of_pos hq
  let a := (q ^ 2)⁻¹
  have ha : 0 < a := inv_pos.mpr hQ
  have has : a < s := by
    have hh : 4 * a ≤ s := by
      change 4 * (q ^ 2)⁻¹ ≤ s
      rw [← div_eq_mul_inv, div_le_iff₀ hQ, mul_comm s]
      exact hs
    linarith
  refine hl q hq hv hs hx ?_ ?_
  · intro z
    exact ⟨μ, inferInstance, physicalBridgePath W 0 a 0 z,
      fun ω => (continuous_physicalBridgePath W 0 a 0 z ω).measurable,
      physicalBridgePath_finitePointSource_moments W hq.le le_rfl ha hv 0 z⟩
  · intro z
    exact ⟨μ, inferInstance, physicalBridgePath W a s z x,
      fun ω => (continuous_physicalBridgePath W a s z x ω).measurable,
      physicalBridgePath_finitePointSource_moments W hq.le ha.le has hv z x,
      physicalBridgePath_stationaryBonus_moments W hF.measurable hFB ha has z x⟩

include W in
/-- The archived point-to-point compact lower bound for the finite
kernel, with the same principal power on the inverse-square slab. -/
theorem exists_finitePointSourceKilledHeatKernel_compact_lower_of_drivingLaw
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {a s y x : ℝ}, (q ^ 2)⁻¹ ≤ a → a ≤ 2 * (q ^ 2)⁻¹ → 4 * a ≤ s →
          |y| ≤ q⁻¹ → |x| ≤ R * Real.sqrt s →
          c / Real.sqrt s * (a / s) ^ ell ≤ finitePointSourceKilledHeatKernel v a s y x := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hN, h⟩ :=
    exists_finitePointSourceKilledHeatKernel_compact_lower_of_bridgeMoments hd hd' Ω
  refine ⟨B, hB, F, hF, hFB, ell, hell, hN, fun R => ?_⟩
  obtain ⟨c, hc, hl⟩ := h R
  refine ⟨c, hc, fun q hq v hv a s y x ha ha' hs hy hx => ?_⟩
  have hpos : 0 < a := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le ha
  have has : a < s := by linarith
  exact hl q hq hv ha ha' hs hy hx μ (physicalBridgePath W a s y x)
    (fun ω => (continuous_physicalBridgePath W a s y x ω).measurable)
    (physicalBridgePath_finitePointSource_moments W hq.le hpos.le has hv y x)
    (physicalBridgePath_stationaryBonus_moments W hF.measurable hFB hpos has y x)

end SBM
