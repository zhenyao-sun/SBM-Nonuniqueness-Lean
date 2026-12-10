import SBM.PhysicalPointSourceTranslation
import SBM.PhysicalKilledHeatPotentialOrder
import SBM.PhysicalBridgePathArchivedKernelBounds

open MeasureTheory Set
open scoped NNReal

namespace SBM

/-- Upper envelopes for a potential dominating a finite point source.
Times `a` and `s` are elapsed from the killing potential's physical
time origin `τ`. The estimates include derivatives inserted at time zero. -/
theorem exists_physicalProposalKernel_upper_of_drivingLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : PhysicalBridgeDrivingLaw μ) {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∃ C > (0 : ℝ),
      ∀ {q c τ M : ℝ}, 0 < q → ∀ {v U : ℝ × ℝ → ℝ}, IsPointSourceLimit q c v →
        Measurable U →
        (∀ r > 0, ∀ x, v (r, x) ≤ U (τ + r, x) ∧ U (τ + r, x) ≤ M / Real.sqrt r) →
        (∀ {a s : ℝ}, 0 < s → 0 ≤ a → a ≤ s / 2 → ∀ y x,
          0 ≤ finitePointSourceKilledHeatKernel U (τ + a) (τ + s) y x ∧
          finitePointSourceKilledHeatKernel U (τ + a) (τ + s) y x ≤
            C * s ^ (-(1 / 2 : ℝ)) * min 1 (((a + (q⁻¹) ^ 2 + (y - c) ^ 2) / s) ^ ell)) ∧
        (∀ {s : ℝ}, 0 < s → ∀ x,
          0 ≤ finitePointSourceKilledHeatKernel U τ (τ + s) c x ∧
          finitePointSourceKilledHeatKernel U τ (τ + s) c x ≤
            C * s ^ (-(1 / 2 : ℝ)) * min 1 ((q ^ 2 * s) ^ (-ell)) *
              Real.exp (-((1 / 3) * (x - c) ^ 2 / s))) := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hnorm, C, hC, hupper⟩ :=
    exists_finitePointSourceKilledHeatKernel_global_upper_of_drivingLaw W hd hd'
  refine ⟨B, hB, F, hF, hFB, ell, hell, hnorm, C, hC, ?_⟩
  intro q c τ M hq v U hv hU hdom
  let V := heatCoordinateShift 0 c v
  have hV : IsPointSourceLimit q 0 V := by simpa only [sub_self] using hv.spatial_shift c
  obtain ⟨hslab, hcenter⟩ := hupper q hq hV
  have hshift (a s y x : ℝ) :
      finitePointSourceKilledHeatKernel V a s (y - c) (x - c) =
        finitePointSourceKilledHeatKernel v a s y x := by
    simpa only [V, add_zero, sub_add_cancel] using
      finitePointSourceKilledHeatKernel_coordinate_shift v 0 c a s (y - c) (x - c)
  have hcompare {a s : ℝ} (ha : 0 ≤ a) (has : a < s) (y x : ℝ) :
      0 ≤ finitePointSourceKilledHeatKernel U (τ + a) (τ + s) y x ∧
      finitePointSourceKilledHeatKernel U (τ + a) (τ + s) y x ≤
        finitePointSourceKilledHeatKernel v a s y x := by
    have hi : IntegrableOn (fun r => M * (Real.sqrt r)⁻¹) (Ioo a s) :=
      ((integrableOn_invSqrt_pos (ha.trans_lt has).le).mono_set (Ioo_subset_Ioo_left ha)).const_mul M
    have hcomp := finitePointSourceKilledHeatKernel_antitone_potential W hv.1
      (measurable_heatCoordinateShift hU τ 0) has hi
      (fun r hr z => (hv.2.1 r (ha.trans_lt hr.1) z).1)
      (fun r hr z => by simpa [heatCoordinateShift, add_comm r τ] using
        (hdom r (ha.trans_lt hr.1) z).1)
      (fun r hr z => by simpa [heatCoordinateShift, add_comm r τ, div_eq_mul_inv] using
        (hdom r (ha.trans_lt hr.1) z).2) y x
    rw [finitePointSourceKilledHeatKernel_coordinate_shift U τ 0, add_zero, add_zero,
      add_comm a τ, add_comm s τ] at hcomp
    exact hcomp
  have hsqrt {s : ℝ} (hs : 0 < s) : C / Real.sqrt s = C * s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · intro a s hs ha ha' y x
    obtain ⟨h₀, h₁⟩ := hcompare (s := s) ha (by linarith) y x
    have h := hslab hs ha ha' (y - c) (x - c)
    rw [hshift, hsqrt hs, ← inv_pow] at h
    exact ⟨h₀, h₁.trans h⟩
  · intro s hs x
    obtain ⟨h₀, h₁⟩ := hcompare (a := 0) le_rfl hs c x
    have h := hcenter hs (x - c)
    have hc := hshift 0 s c x
    rw [sub_self] at hc
    rw [hc, hsqrt hs] at h
    rw [show -(1 / 3 : ℝ) * (x - c) ^ 2 / s = -((1 / 3) * (x - c) ^ 2 / s) by ring] at h
    simpa only [add_zero] using And.intro h₀ (h₁.trans h)

/-- The normalized centered envelope used in the two-time proposal law.
The unit-mass Gaussian on the right has variance `3s/2`. -/
theorem normalized_physicalProposalKernel_le_gaussian {q s ell C K x : ℝ}
    (hq : 0 < q) (hs : 0 < s) (hC : 0 ≤ C)
    (hK : K ≤ C * s ^ (-(1 / 2 : ℝ)) * min 1 ((q ^ 2 * s) ^ (-ell)) *
      Real.exp (-((1 / 3) * x ^ 2 / s))) :
    q ^ (2 * ell) * K ≤
      (C * Real.sqrt (3 * Real.pi)) * s ^ (-ell) * heatKernel (3 / 2 * s) x := by
  have hQ : 0 < q ^ (2 * ell) := Real.rpow_pos_of_pos hq _
  have hcancel : q ^ (2 * ell) * (q ^ 2 * s) ^ (-ell) = s ^ (-ell) := by
    rw [Real.mul_rpow (sq_nonneg q) hs.le, ← Real.rpow_natCast_mul hq.le]
    norm_num
    rw [Real.rpow_neg hq.le, ← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
  have hG : s ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 / 3) * x ^ 2 / s)) =
      Real.sqrt (3 * Real.pi) * heatKernel (3 / 2 * s) x := by
    rw [heatKernel, if_pos (by positivity), Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
    rw [show 2 * Real.pi * (3 / 2 * s) = (3 * Real.pi) * s by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 3 * Real.pi), mul_inv_rev]
    rw [show -(x ^ 2) / (2 * (3 / 2 * s)) = -((1 / 3) * x ^ 2 / s) by
      field_simp]
    have hP : (Real.sqrt (3 * Real.pi)) ≠ 0 := by positivity
    field_simp
  calc
    _ ≤ q ^ (2 * ell) * (C * s ^ (-(1 / 2 : ℝ)) *
        ((q ^ 2 * s) ^ (-ell)) * Real.exp (-((1 / 3) * x ^ 2 / s))) := by
      refine mul_le_mul_of_nonneg_left (hK.trans ?_) hQ.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (Real.exp_pos _).le
    _ = C * (q ^ (2 * ell) * (q ^ 2 * s) ^ (-ell)) *
        (s ^ (-(1 / 2 : ℝ)) * Real.exp (-((1 / 3) * x ^ 2 / s))) := by ring
    _ = _ := by rw [hcancel, hG]; ring

/-- The short-time point-to-point lower estimate needed on the proposal
insertion slab. The accumulated loss scales as `q * sqrt s`. -/
theorem finitePointSourceKilledHeatKernel_shortTime_lower_of_drivingLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : PhysicalBridgeDrivingLaw μ) {q c s : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q c v) (y x : ℝ) :
    heatKernel s (x - y) * Real.exp (-(2 * (q / Real.sqrt (2 * Real.pi)) * Real.sqrt s)) ≤
      finitePointSourceKilledHeatKernel v 0 s y x := by
  let b (r : ℝ) := (q / Real.sqrt (2 * Real.pi)) * (Real.sqrt r)⁻¹
  have hI : IntegrableOn b (Ioo 0 s) := (integrableOn_invSqrt_pos hs.le).const_mul _
  have huv : ∀ r ∈ Ioo 0 s, ∀ z, 0 ≤ v (r, z) ∧ v (r, z) ≤ b r := by
    intro r hr z
    have h := hv.2.1 r hr.1 z
    have hV : IsPointSourceLimit q 0 (heatCoordinateShift 0 c v) := by
      simpa only [sub_self] using hv.spatial_shift c
    have hB := finitePointSource_potential_abs_bound hq hr.1 hV (z - c)
    have he : heatCoordinateShift 0 c v (r, z - c) = v (r, z) := by simp [heatCoordinateShift]
    rw [he, abs_of_nonneg h.1, div_eq_mul_inv (q / Real.sqrt (2 * Real.pi))] at hB
    exact ⟨h.1, hB⟩
  have he : (∫ r in Ioo 0 s, b r) = 2 * (q / Real.sqrt (2 * Real.pi)) * Real.sqrt s := by
    simp only [b, integral_const_mul, integral_invSqrt_pos hs.le]
    ring
  simpa only [he, sub_zero] using
    finitePointSourceKilledHeatKernel_ge_free_mul_exp W hv.1 hs hI huv y x

end SBM
