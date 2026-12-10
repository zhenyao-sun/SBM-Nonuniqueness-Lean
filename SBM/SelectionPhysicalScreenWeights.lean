import SBM.SelectionScreenKernelWeights
import SBM.SelectionFiniteKernelComparison
import SBM.PhysicalProposalKernelEstimates

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SBM.SelectionPhysicalScreenWeights

open SBM SBM.SelectionScreenKernelWeights SBM.SelectionTerminalScreenPairing

/-- The weight bounds at any pole use the same global spectral upper
bound, with the positive-time free domination proved for the physical
point-source potential. -/
theorem physical_screen_weights {ell C ζ : ℝ} (hell : ell < 1)
    (hC : 0 < C) (hζ : 0 ≤ ζ) (hgap : 1/2+ζ < ell)
    (hEarly : ∀ {q : ℝ} {V : ℝ × ℝ → ℝ}, 0 < q → IsPointSourceLimit q 0 V →
      ∀ {v s : ℝ}, 0 < s → 0 ≤ v → v ≤ s/2 → ∀ y x,
      finitePointSourceKilledHeatKernel V v s y x ≤ C * s^(-(1/2 : ℝ)) *
        min 1 (((v+(q⁻¹)^2+y^2)/s)^ell)) :
    ∃ L₁ > (0 : ℝ), ∃ L₂ > (0 : ℝ),
      ∀ {q c a s : ℝ} {V : ℝ × ℝ → ℝ}, 0 < q → IsPointSourceLimit q c V →
        0 < a → (q⁻¹)^2 ≤ a → 0 < s → ∀ x : ℝ,
        (∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel V 0 s y x *
          screenWeight a 0 ζ c y)) ≤ ENNReal.ofReal (L₁*screenWeight a s ζ c x) ∧
        (∫⁻ v in Ioo 0 s, ∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel V v s y x *
          screenWeight a v ζ c y^2)) ≤ ENNReal.ofReal (L₂*screenWeight a s ζ c x) := by
  obtain ⟨L₁,hL₁,h₁⟩ := linear_screen_weight hζ hell hgap hC
  obtain ⟨L₂,hL₂,h₂⟩ := quadratic_screen_weight hζ hell hgap hC
  refine ⟨L₁,hL₁,L₂,hL₂,?_⟩
  intro q c a s V hq hV ha hqa hs x
  let U := heatCoordinateShift 0 c V
  have hU : IsPointSourceLimit q 0 U := by simpa only [sub_self] using hV.spatial_shift c
  have hK : ScreenKernelBounds (finitePointSourceKilledHeatKernel U) q ell C := by
    refine ⟨?_, hEarly hq hU⟩
    intro v t hv ht y z
    exact finitePointSourceKilledHeatKernel_mem_Icc_free hq.le hv ht hU y z
  have htrans (v : ℝ) (f : ℝ → ℝ) (hf : ∀ y, f (y+c) = screenWeight a v ζ 0 y)
      (n : ℕ) :
      (∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel V v s y x * f y^n)) =
        ∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel U v s y (x-c) *
          screenWeight a v ζ 0 y^n) := by
    rw [← lintegral_add_right_eq_self (fun y => ENNReal.ofReal
      (finitePointSourceKilledHeatKernel V v s y x * f y^n)) c]
    congr 1
    funext y
    rw [hf y]
    simp only [U, finitePointSourceKilledHeatKernel_coordinate_shift, add_zero, sub_add_cancel]
  have he (v y : ℝ) : screenWeight a v ζ c (y+c) = screenWeight a v ζ 0 y := by
    simp only [screenWeight, add_sub_cancel_right, sub_zero]
  constructor
  · simpa only [pow_one] using (htrans 0 (screenWeight a 0 ζ c) (he 0) 1).trans_le
      (by simpa only [pow_one, screenWeight, sub_zero] using h₁ hK ha hqa hs (x-c))
  · simp_rw [htrans _ _ (he _) 2]
    simpa only [screenWeight, sub_zero] using h₂ hK ha hqa hs (x-c)

private theorem measurable_physical_screen_slice {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    {q c : ℝ} (hq : 0 < q) {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Measurable (fun y => finitePointSourceKilledHeatKernel V 0 s y x) := by
  have hm := SelectionFiniteKernelComparison.measurable_kernelOn W hV.1
    (B := q * SelectionScreenedVariance.kernelConstant) (by
      intro r hr z
      rw [abs_of_nonneg (hV.2.1 r hr z).1, mul_assoc]
      change V (r,z) ≤ q *
        ((Real.sqrt (2*Real.pi))⁻¹ * (Real.sqrt r)⁻¹)
      rw [← SelectionFinitePointMild.finiteHeat_kernel_zero_invSqrt hr]
      exact (hV.2.1 r hr z).2.trans
        (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq.le))
    (measurable_const (a := 0)) (measurable_const (a := s)) measurable_id
    (measurable_const (a := x))
  simpa only [SelectionFiniteKernelComparison.kernelOn_eq le_rfl hs] using hm

/-- The linear estimate also gives the ordinary integral and its
integrability for the initial datum in the causal perturbation. -/
theorem physical_screen_linear_integrable {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ s x M : ℝ} (hq : 0 < q) (ha : 0 < a) (hs : 0 < s)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V)
    (h : (∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel V 0 s y x *
      screenWeight a 0 ζ c y)) ≤ ENNReal.ofReal M) :
    Integrable (fun y => finitePointSourceKilledHeatKernel V 0 s y x * screenWeight a 0 ζ c y) ∧
      (∫ y, finitePointSourceKilledHeatKernel V 0 s y x * screenWeight a 0 ζ c y) ≤ max 0 M := by
  let U := heatCoordinateShift 0 c V
  have hU : IsPointSourceLimit q 0 U := by simpa only [sub_self] using hV.spatial_shift c
  have hK (y : ℝ) : 0 ≤ finitePointSourceKilledHeatKernel V 0 s y x := by
    have hh := (finitePointSourceKilledHeatKernel_mem_Icc_free hq.le le_rfl hs hU (y-c) (x-c)).1
    simpa only [U, finitePointSourceKilledHeatKernel_coordinate_shift, add_zero, sub_add_cancel] using hh
  have hW (y : ℝ) : 0 ≤ screenWeight a 0 ζ c y := by
    unfold screenWeight
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (by positivity) _)
  have hm : Measurable (fun y => screenWeight a 0 ζ c y) := by
    unfold screenWeight
    fun_prop
  have hi : Integrable (fun y => finitePointSourceKilledHeatKernel V 0 s y x *
      screenWeight a 0 ζ c y) :=
    ⟨((measurable_physical_screen_slice W hq hV hs x).mul hm).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun y => mul_nonneg (hK y) (hW y)))).2
        (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => mul_nonneg (hK y) (hW y)))
    hi.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal'.trans (max_comm M 0))

/-- A common spectral exponent supplies the prefix estimates at
`ζ = 0` and all admissible faster-decaying single-scale estimates. -/
theorem exists_physical_screen_weights_of_drivingLaw {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    {d : ℝ} (hd : 1/4 < d) (hd' : d < 1/2) :
    ∃ ell ∈ Ioo (1/2 : ℝ) 1, ∀ ζ ≥ 0, 1/2+ζ < ell →
    ∃ L₁ > (0 : ℝ), ∃ L₂ > (0 : ℝ),
      ∀ {q c a s : ℝ} {V : ℝ × ℝ → ℝ}, 0 < q → IsPointSourceLimit q c V →
        0 < a → (q⁻¹)^2 ≤ a → 0 < s → ∀ x : ℝ,
        (∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel V 0 s y x *
          screenWeight a 0 ζ c y)) ≤ ENNReal.ofReal (L₁*screenWeight a s ζ c x) ∧
        (∫⁻ v in Ioo 0 s, ∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel V v s y x *
          screenWeight a v ζ c y^2)) ≤ ENNReal.ofReal (L₂*screenWeight a s ζ c x) := by
  obtain ⟨M, hM, F, hF, hFB, ell, hell, hNorm, C, hC, hAll⟩ :=
    exists_physicalProposalKernel_upper_of_drivingLaw W hd hd'
  refine ⟨ell,hell,fun ζ hζ hz => physical_screen_weights hell.2 hC hζ hz ?_⟩
  intro q V hq hV v s hs hv hvs y x
  have hDom (r : ℝ) (hr : 0 < r) (z : ℝ) :
      V (r,z) ≤ V (0+r,z) ∧ V (0+r,z) ≤ (q*(Real.sqrt (2*Real.pi))⁻¹)/Real.sqrt r := by
    simp only [zero_add, le_refl, true_and]
    exact ((hV.2.1 r hr z).2.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq.le)).trans_eq
      (by rw [SelectionFinitePointMild.finiteHeat_kernel_zero_invSqrt hr, div_eq_mul_inv, mul_assoc])
  simpa only [zero_add, sub_zero] using ((hAll hq hV hV.1 hDom).1 hs hv hvs y x).2

end SBM.SelectionPhysicalScreenWeights
