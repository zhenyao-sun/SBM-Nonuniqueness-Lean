import SBM.SelectionPhysicalScreenPerturbation

open MeasureTheory Set

namespace SBM.SelectionPhysicalScreenFeynmanKac

open SBM SBM.SelectionScreenedVariance SBM.SelectionTerminalScreenPairing
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionFiniteKernelComparison

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private theorem bridge_cost_measurable (W : PhysicalBridgeDrivingLaw ν)
    {V : ℝ × ℝ → ℝ} (hV : Measurable V) (s y x : ℝ) :
    Measurable (fun ω => ∫ r in Ioo 0 s, V (r,physicalBridgePath W 0 s y x ω r)) :=
  (hV.comp (measurable_snd.prodMk (measurable_physicalBridgePath W 0 s y x))).stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure ν] in
private theorem bridge_cost_integrable (W : PhysicalBridgeDrivingLaw ν)
    {V : ℝ × ℝ → ℝ} (hV : Measurable V) {s : ℝ} {d : ℝ → ℝ}
    (hd : IntegrableOn d (Ioo 0 s)) (hbound : ∀ r ∈ Ioo 0 s, ∀ z, |V (r,z)| ≤ d r)
    (y x : ℝ) (ω : Ξ) :
    IntegrableOn (fun r => V (r,physicalBridgePath W 0 s y x ω r)) (Ioo 0 s) :=
  hd.mono' (hV.comp (measurable_id.prodMk
    (continuous_physicalBridgePath W 0 s y x ω).measurable)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => (Real.norm_eq_abs _).trans_le (hbound r hr _))

/-- Subtracting a nonnegative perturbation from the killing potential
multiplies the actual physical bridge weight by the exponential of its
path integral. This applies to a possibly signed perturbed potential. -/
theorem kernel_subtract_compare (W : PhysicalBridgeDrivingLaw ν)
    {V H : ℝ × ℝ → ℝ} (hV : Measurable V) (hH : Measurable H)
    {s : ℝ} (hs : 0 < s) {b d : ℝ → ℝ}
    (hb : IntegrableOn b (Ioo 0 s)) (hd : IntegrableOn d (Ioo 0 s))
    (hVb : ∀ r ∈ Ioo 0 s, ∀ z, 0 ≤ V (r,z) ∧ V (r,z) ≤ b r)
    (hHd : ∀ r ∈ Ioo 0 s, ∀ z, 0 ≤ H (r,z) ∧ H (r,z) ≤ d r) (y x : ℝ) :
    let K := finitePointSourceKilledHeatKernel V 0 s y x
    let K' := finitePointSourceKilledHeatKernel (V-H) 0 s y x
    0 < K ∧ K ≤ K' ∧ K' ≤ Real.exp (∫ r in Ioo 0 s, d r)*K := by
  let γ := physicalBridgePath W 0 s y x
  let B (ω : Ξ) := Real.exp (-(∫ r in Ioo 0 s, V (r,γ ω r)))
  let P (ω : Ξ) := ∫ r in Ioo 0 s, H (r,γ ω r)
  have hv (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) : |V (r,z)| ≤ b r :=
    (abs_of_nonneg (hVb r hr z).1).trans_le (hVb r hr z).2
  have hh (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) : |H (r,z)| ≤ d r :=
    (abs_of_nonneg (hHd r hr z).1).trans_le (hHd r hr z).2
  have hB₀ (ω : Ξ) : 0 ≤ B ω := (Real.exp_pos _).le
  have hB : Integrable B ν := by
    refine (integrable_const (1 : ℝ)).mono'
      (bridge_cost_measurable W hV s y x).neg.exp.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hB₀ ω)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (setIntegral_nonneg measurableSet_Ioo fun r hr => (hVb r hr _).1))
  have hP (ω : Ξ) : 0 ≤ P ω ∧ P ω ≤ ∫ r in Ioo 0 s, d r :=
    ⟨setIntegral_nonneg measurableSet_Ioo fun r hr => (hHd r hr _).1,
      setIntegral_mono_on (bridge_cost_integrable W hH hd hh y x ω) hd measurableSet_Ioo
        (fun r hr => (hHd r hr _).2)⟩
  obtain ⟨_, hLower, hUpper⟩ := feynmanKac_weight_comparison hB (ae_of_all _ hB₀)
    (bridge_cost_measurable W hH s y x).aestronglyMeasurable (ae_of_all _ hP)
  have hSigned (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) : |(V-H) (r,z)| ≤ b r+d r :=
    (abs_sub _ _).trans (add_le_add (hv r hr z) (hh r hr z))
  have hCalc : finitePointSourceKilledHeatKernel (V-H) 0 s y x =
      heatKernel (s-0) (x-y) * (∫ ω, B ω * Real.exp (P ω) ∂ν) := by
    rw [finitePointSourceKilledHeatKernel_eq_physicalBridgeWeight W (V := V-H) (hV.sub hH)
      hs (hb.add hd) hSigned y x]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ω => by
      change Real.exp (-(∫ r in Ioo 0 s, V (r,γ ω r)-H (r,γ ω r))) = _
      rw [integral_sub (bridge_cost_integrable W hV hb hv y x ω)
        (bridge_cost_integrable W hH hd hh y x ω), neg_sub, sub_eq_neg_add, Real.exp_add])
  have hRef : finitePointSourceKilledHeatKernel V 0 s y x =
      heatKernel (s-0) (x-y) * (∫ ω, B ω ∂ν) :=
    finitePointSourceKilledHeatKernel_eq_physicalBridgeWeight W hV hs hb hv y x
  have hFree : 0 < heatKernel (s-0) (x-y) := by rw [sub_zero, heatKernel, if_pos hs]; positivity
  dsimp only
  refine ⟨(mul_pos hFree (Real.exp_pos _)).trans_le
    (finitePointSourceKilledHeatKernel_ge_free_mul_exp W hV hs hb hVb y x), ?_, ?_⟩
  · rw [hRef, hCalc]
    exact mul_le_mul_of_nonneg_left hLower hFree.le
  · rw [hRef, hCalc]
    exact (mul_le_mul_of_nonneg_left hUpper hFree.le).trans_eq (by ring)

/-- The comparison factor for the constructed screen perturbation has
the exact time integral used by the single and prefix moment proof. -/
theorem physical_screen_killed_comparison (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 ≤ tilt) (hA : 0 ≤ A) {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    {s : ℝ} (hs : 0 < s) (y x : ℝ) :
    let K := finitePointSourceKilledHeatKernel V 0 s y x
    let K' := finitePointSourceKilledHeatKernel (V-H) 0 s y x
    0 < K ∧ K ≤ K' ∧ K' ≤ Real.exp (A*tilt*∫ r in Ioc 0 s, a^ζ*(a+r)^(-(1+ζ)))*K := by
  have hb : IntegrableOn (fun r => (q*kernelConstant)*(Real.sqrt r)⁻¹) (Ioo 0 s) :=
    ((integrableOn_invSqrt_pos hs.le).mono_set (Ioo_subset_Ioo_left le_rfl)).const_mul _
  have hd : IntegrableOn (fun r => a^ζ*(a+r)^(-(1+ζ))) (Ioo 0 s) :=
    (time_weight_integrable ha).mono_set Ioo_subset_Ioc_self
  have hv (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) :
      0 ≤ V (r,z) ∧ V (r,z) ≤ (q*kernelConstant)*(Real.sqrt r)⁻¹ :=
    ⟨(hV.2.1 r hr.1 z).1, (le_abs_self _).trans (point_source_invSqrt_envelope hq.le hV hr.1 z)⟩
  have hh (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) :
      0 ≤ H (r,z) ∧ H (r,z) ≤ A*tilt*(a^ζ*(a+r)^(-(1+ζ))) :=
    ⟨hH.nonneg r z, (hH.envelope r hr.1.le z).trans
      (mul_le_mul_of_nonneg_left (screenWeight_le_time ha hr.1.le hζ) (mul_nonneg hA htilt))⟩
  simpa only [integral_const_mul, ← integral_Ioc_eq_integral_Ioo] using
    kernel_subtract_compare W hV.1 hH.measurable hs hb (hd.const_mul (A*tilt)) hv hh y x


private theorem screenWeight_le_invSqrt {a r ζ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hζ : 0 ≤ ζ) (c z : ℝ) :
    screenWeight a r ζ c z ≤ (Real.sqrt a)⁻¹*(Real.sqrt r)⁻¹ := by
  have ht : 0 < a+r := add_pos ha hr
  have hc : a ≤ a+r := le_add_of_nonneg_right hr.le
  have he : a^ζ * (a+r)^(-(1+ζ)) = (a^ζ/(a+r)^ζ)*(a+r)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_one, mul_inv_rev, div_eq_mul_inv]
    ring
  have hd : a^ζ/(a+r)^ζ ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos ht _)).mpr (Real.rpow_le_rpow ha.le hc hζ)
  have hprod : Real.sqrt a * Real.sqrt r ≤ a+r := calc
    _ ≤ Real.sqrt (a+r)*Real.sqrt (a+r) :=
      mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt (by linarith))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt ht.le
  calc
    _ ≤ a^ζ*(a+r)^(-(1+ζ)) := screenWeight_le_time ha hr.le hζ
    _ ≤ (a+r)⁻¹ := he.trans_le (mul_le_of_le_one_left (by positivity) hd)
    _ ≤ _ := by
      rw [← mul_inv]
      exact (inv_le_inv₀ ht (show 0 < Real.sqrt a * Real.sqrt r by positivity)).mpr hprod

/-- The signed perturbed kernel is jointly measurable in all four
variables. Its initial-time singularity is still bounded by an
integrable inverse-square-root envelope. -/
theorem measurable_perturbed_screen_kernelOn (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 ≤ tilt) (hA : 0 ≤ A) {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    {σ : Type*} [MeasurableSpace σ] {v s y x : σ → ℝ}
    (hv : Measurable v) (hs : Measurable s) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p => kernelOn (V-H) (v p) (s p) (y p) (x p)) := by
  refine measurable_kernelOn W (hV.1.sub hH.measurable)
    (B := q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹) ?_ hv hs hy hx
  intro r hr z
  have he : |H (r,z)| ≤ A*tilt*((Real.sqrt a)⁻¹*(Real.sqrt r)⁻¹) := by
    rw [abs_of_nonneg (hH.nonneg r z)]
    exact (hH.envelope r hr.le z).trans (mul_le_mul_of_nonneg_left
      (screenWeight_le_invSqrt ha hr hζ c z) (mul_nonneg hA htilt))
  exact ((abs_sub _ _).trans (add_le_add (point_source_invSqrt_envelope hq.le hV hr z) he)).trans_eq (by ring)

end SBM.SelectionPhysicalScreenFeynmanKac
