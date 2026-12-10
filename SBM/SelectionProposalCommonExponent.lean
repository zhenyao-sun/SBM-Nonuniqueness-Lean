import SBM.SelectionProposalPhysicalMoments
import SBM.SelectionProposalInitialKernel

open MeasureTheory Set
open scoped NNReal

namespace SBM.SelectionProposalPhysicalMoments

open SBM SBM.SelectionFiniteKernelComparison

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

/-- The positive-start compact lower bound for a centered point source. -/
def PhysicalProposalCompactLower (ell : ℝ) : Prop :=
  ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ {q a s y x : ℝ}, 0 < q →
    ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
    (q^2)⁻¹ ≤ a → 4*a ≤ s → |y| ≤ Real.sqrt a → |x| ≤ R*Real.sqrt s →
      c / Real.sqrt s * (a/s)^ell ≤ finitePointSourceKilledHeatKernel v a s y x

/-- Early-time envelope for the same killed kernel and exponent
used by the point and two-time proposal laws. -/
def PhysicalProposalEarlyEnvelope (ell C : ℝ) : Prop :=
  ∀ {q : ℝ} {V : ℝ × ℝ → ℝ}, 0 < q → IsPointSourceLimit q 0 V →
    ∀ {v s : ℝ}, 0 < s → 0 ≤ v → v ≤ s / 2 → ∀ y x,
      finitePointSourceKilledHeatKernel V v s y x ≤ C * s ^ (-(1 / 2 : ℝ)) *
        min 1 (((v + (q⁻¹)^2 + y^2) / s)^ell)

/-- The comparison to a single stationary physical kernel supplies
both proposal estimates at its very same principal exponent. -/
theorem exists_physicalProposal_common_exponent_with_early (W : PhysicalBridgeDrivingLaw ν)
    {d : ℝ} (hd : 1/4 < d) (hd' : d < 1/2) :
    ∃ ell ∈ Ioo (1/2 : ℝ) 1, ∃ C > (0 : ℝ),
      PhysicalSingleProposalEnvelope ell C ∧ PhysicalProposalCompactLower ell ∧
        PhysicalProposalEarlyEnvelope ell C := by
  obtain ⟨B, _, F, hF, hFB, ell, hell, hNorm, K, hK, hComp⟩ :=
    exists_finitePointSourceKilledHeatKernel_uniform_comparison_of_bridgeMoments hd hd' Ξ
  have hBoth {q : ℝ} (hq : 0 < q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
      {a s : ℝ} (ha : (q^2)⁻¹ ≤ a) (hs : a < s) (y x : ℝ) :
      finitePointSourceKilledHeatKernel v a s y x ∈
        Icc (pointSourcePhysicalStationaryKernel F B a s y x)
          (K * pointSourcePhysicalStationaryKernel F B a s y x) := by
    have ha' := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le ha
    exact hComp q hq hv ha hs ν (physicalBridgePath W a s y x)
      (fun ω => (continuous_physicalBridgePath W a s y x ω).measurable)
      (physicalBridgePath_finitePointSource_moments W hq.le ha'.le hs hv y x)
      (physicalBridgePath_stationaryBonus_moments W hF.measurable hFB ha' hs y x)
  obtain ⟨C, hC, hUp⟩ :=
    finitePointSourceKilledHeatKernel_global_upper_of_comparison hF.measurable hFB hell hNorm hK.le
  have hUV {q c : ℝ} (hq : 0 < q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q c v) :=
    hUp q hq (show IsPointSourceLimit q 0 (heatCoordinateShift 0 c v) by
      simpa only [sub_self] using hv.spatial_shift c)
      (fun ha hs => finitePointSourceKilledHeatKernel_mem_Icc_free hq.le ha hs
        (by simpa only [sub_self] using hv.spatial_shift c))
      (fun ha hs y x => (hBoth hq (by simpa only [sub_self] using hv.spatial_shift c) ha hs y x).2)
  have hshift (v : ℝ × ℝ → ℝ) (c r s y x : ℝ) :
      finitePointSourceKilledHeatKernel (heatCoordinateShift 0 c v) r s (y-c) (x-c) =
        finitePointSourceKilledHeatKernel v r s y x := by
    simpa only [add_zero, sub_add_cancel] using
      finitePointSourceKilledHeatKernel_coordinate_shift v 0 c r s (y-c) (x-c)
  have hScale {s : ℝ} (hs : 0 < s) : C / Real.sqrt s = C * s ^ (-(1/2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le, div_eq_mul_inv]
  refine ⟨ell, hell, C, hC, ⟨?_, ?_⟩, ?_⟩
  · intro q c s hq hs v hv x
    have hc := (hUV hq hv).2 hs (x-c)
    have ht := hshift v c 0 s c x
    rw [sub_self] at ht
    rw [ht, hScale hs, show -(1/3 : ℝ) * (x-c)^2/s = -((1/3)*(x-c)^2/s) by ring] at hc
    simpa only [kernelOn_eq le_rfl hs] using hc
  · intro q c s hq hs v hv y x
    have hu := (hUV hq hv).1 hs le_rfl (by linarith : (0 : ℝ) ≤ s/2) (y-c) (x-c)
    rw [hshift v c 0 s y x, hScale hs, zero_add, ← inv_pow] at hu
    simpa only [kernelOn_eq le_rfl hs, SelectionMixedUpper.offDiagonalEnvelope, mul_assoc] using hu
  refine ⟨?_, ?_⟩
  · intro R
    obtain ⟨φ, hn, hpos, hEig⟩ := exists_ouKilledL2Semigroup_common_top_eigenvector hF.measurable hFB
    have hE (t : ℝ≥0) : ouKilledL2Semigroup hF.measurable hFB t φ =
        Real.exp (-ell * (t : ℝ)) • φ := by rw [hEig, hNorm]
    obtain ⟨c, hc, _, _, hLow⟩ :=
      pointSourcePhysicalStationaryKernel_two_sided_compact
        (ouKilledReferenceKernel_two_sided_compact hF.measurable hFB hn hpos hE hNorm) (max R 1)
    refine ⟨c, hc, ?_⟩
    intro q a s y x hq v hv ha hs hy hx
    have ha₀ := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le ha
    have has : a < s := by linarith
    have hy' : |y| ≤ max R 1 * Real.sqrt a := hy.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right R (1 : ℝ)) (Real.sqrt_nonneg a))
    have hx' : |x| ≤ max R 1 * Real.sqrt s :=
      hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    exact (hLow ha₀ hs hy' hx').1.trans (hBoth hq hv ha has y x).1
  · intro q V hq hV v s hs hv hvs y x
    have he := (hUV hq hV).1 hs hv hvs y x
    have h₀ : heatCoordinateShift 0 0 V = V := by
      funext p
      simp [heatCoordinateShift]
    rw [h₀, hScale hs, ← inv_pow] at he
    simpa only [sub_zero] using he

/-- The physical upper and compact lower bounds share a single exponent. -/
theorem exists_physicalProposal_common_exponent (W : PhysicalBridgeDrivingLaw ν)
    {d : ℝ} (hd : 1/4 < d) (hd' : d < 1/2) :
    ∃ ell ∈ Ioo (1/2 : ℝ) 1, ∃ C > (0 : ℝ),
      PhysicalSingleProposalEnvelope ell C ∧ PhysicalProposalCompactLower ell := by
  obtain ⟨ell, hell, C, hC, hUp, hLow, _⟩ :=
    exists_physicalProposal_common_exponent_with_early W hd hd'
  exact ⟨ell, hell, C, hC, hUp, hLow⟩

end SBM.SelectionProposalPhysicalMoments
