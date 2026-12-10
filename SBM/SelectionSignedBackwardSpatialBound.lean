import SBM.SelectionScreenGlobalGaussian
import SBM.SelectionWeightedBackwardEnvelope
import SBM.SelectionTerminalScreenLimit

open MeasureTheory Set Filter

namespace SBM.SelectionSignedBackwardSpatialBound

open SBM SBM.SelectionLimit SBM.SelectionInitialLocalization
open SBM.SelectionScreenInitialEnvelope SBM.SelectionScreenGlobalGaussian
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionSignedScreenKernelRestart
open SBM.SelectionScreenedVariance SBM.SelectionPhysicalScreenFeynmanKac
open SBM.SelectionFiniteKernelComparison SBM.SelectionWeightedBackwardEnvelope

private theorem gaussian_heat_horizon {G : ℝ → ℝ} (hG : Measurable G)
    {b B c T s : ℝ} (hb : 0 < b) (hB : 0 ≤ B) (hT : 0 < T)
    (hG₀ : ∀ y, 0 ≤ G y) (hGb : ∀ y, G y ≤ B*Real.exp (-b*(y-c)^2)) (hs : s ≤ T) (y : ℝ) :
    heatFlow G s y ≤ B*Real.exp (-(b/(1+2*b*T))*(y-c)^2) := by
  let g (z : ℝ) := Real.exp (-b*(z-c)^2)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hg₁ (z : ℝ) : g z ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))
  have hgb (z : ℝ) : |B*g z| ≤ B := by
    rw [abs_of_nonneg (mul_nonneg hB (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hB (hg₁ z)
  have hGb' (z : ℝ) : |G z| ≤ B := by
    rw [abs_of_nonneg (hG₀ z)]
    exact (hGb z).trans (mul_le_of_le_one_right hB (hg₁ z))
  have hden : 0 < 1+2*b*T := by positivity
  have hc : (b*T/(1+2*b*T))*(1+2*(b*T)) ≤ b*T := by
    rw [show 1+2*(b*T) = 1+2*b*T by ring,div_mul_cancel₀ _ hden.ne']
  have h := heatFlow_gaussian_screen_le (mul_pos hb hT)
    (div_nonneg (mul_nonneg hb.le hT.le) hden.le) hc hT hs (x := c) (y := y)
  have hL (z : ℝ) : Real.exp (-(b*T)*(z-c)^2/T) = g z := by
    congr 1
    dsimp [g]
    field_simp
  rw [show (fun z => Real.exp (-(b*T)*(z-c)^2/T)) = g from funext hL] at h
  have hR : -(b*T/(1+2*b*T))*(y-c)^2/T = -(b/(1+2*b*T))*(y-c)^2 := by
    field_simp
  rw [hR] at h
  refine (heatFlow_mono_bounded hG (hg.const_mul B) hGb' hgb hGb s y).trans ?_
  rw [heatFlow_const_mul]
  exact mul_le_mul_of_nonneg_left h hB

private theorem heatKernel_le_gaussian_slab {ε s T : ℝ} (hε : 0 < ε)
    (hs : s ∈ Icc ε T) (z : ℝ) :
    heatKernel s z ≤ heatKernel ε 0 * Real.exp (-(1/(2*T))*z^2) := by
  have hs₀ := hε.trans_le hs.1
  have hT := hs₀.trans_le hs.2
  have h₁ : (Real.sqrt (2*Real.pi*s))⁻¹ ≤ heatKernel ε 0 := by
    have h := heatKernel_zero_antitone hε hs.1
    rw [heatKernel,if_pos hs₀,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,
      Real.exp_zero,mul_one] at h
    exact h
  have hi : (2*T)⁻¹ ≤ (2*s)⁻¹ :=
    (inv_le_inv₀ (by positivity : 0 < 2*T) (by positivity : 0 < 2*s)).mpr (by linarith only [hs.2])
  have h₂ : -z^2/(2*s) ≤ -(1/(2*T))*z^2 := by
    have h := mul_le_mul_of_nonneg_right hi (sq_nonneg z)
    simp only [div_eq_mul_inv,one_mul] at ⊢
    linarith only [h]
  rw [heatKernel,if_pos hs₀]
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le (heatKernel_nonneg _ _)

private theorem gaussian_weight_integrable {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    Integrable (fun y : ℝ => Real.exp |y| * Real.exp (-β*(y-c)^2)) := by
  let w : WeightedProfile := BoundedContinuousFunction.const ℝ 1
  have hw (y : ℝ) : fieldValue w y = Real.exp |y| := by
    simp [w,fieldValue,max_eq_left (Real.exp_pos _).le]
  have hi := gaussianTest_field_integrable hβ (a := 1) zero_lt_one w c
  have he (y : ℝ) : gaussianTest β 1 c y * fieldValue w y =
      Real.exp |y| * Real.exp (-β*(y-c)^2) := by
    rw [hw,gaussianTest,inv_one,div_one,one_mul,mul_comm]
  simpa only [he] using hi

/-- The signed heat test and its actual derivative have one common Gaussian
majorant on every closed positive-lag slab. The amplitude may diverge
as the lower endpoint approaches zero. -/
theorem signed_positive_lag_spatial_majorant {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b B ε T : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    (hε : 0 < ε) (hεT : ε ≤ T)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y) (hGb : ∀ y, G y ≤ B*Real.exp (-b*(y-c)^2)) :
    ∃ L β : ℝ, 0 ≤ L ∧ 0 < β ∧ ∀ s ∈ Icc ε T, ∀ y,
      |(V-H) (s,y)| ≤ L*Real.exp (-β*(y-c)^2) ∧
      finitePointSourceKilledHeatKernel (V-H) 0 s c y ∈ Icc 0 (L*Real.exp (-β*(y-c)^2)) := by
  let M := A*tilt*a⁻¹
  let K := q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹
  let β₁ := 1/(2*T)
  let β₂ := b/(1+2*b*T)
  let β := min β₁ β₂
  let L₁ := q*heatKernel ε 0
  let L₂ := Real.exp (M*T)*(tilt*B)
  let L₃ := heatKernel ε 0*Real.exp (2*K*Real.sqrt T)
  have hT := hε.trans_le hεT
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : 0 ≤ K := by dsimp [K]; unfold kernelConstant; positivity
  have hL₁ : 0 ≤ L₁ := mul_nonneg hq.le (heatKernel_nonneg _ _)
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  have hL₃ : 0 ≤ L₃ := mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le
  have hβ : 0 < β := lt_min (by dsimp [β₁]; positivity) (by dsimp [β₂]; positivity)
  refine ⟨L₁+L₂+L₃, β, by positivity, hβ, ?_⟩
  intro s hs y
  have hs₀ := hε.trans_le hs.1
  have hg (j : ℝ) (hj : β ≤ j) : Real.exp (-j*(y-c)^2) ≤ Real.exp (-β*(y-c)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hj) (sq_nonneg _))
  have hp := (heatKernel_le_gaussian_slab hε hs (y-c)).trans
    (mul_le_mul_of_nonneg_left (hg β₁ (min_le_left _ _)) (heatKernel_nonneg _ _))
  have hv : |V (s,y)| ≤ L₁*Real.exp (-β*(y-c)^2) := by
    rw [abs_of_nonneg (hV.2.1 s hs₀ y).1]
    exact ((hV.2.1 s hs₀ y).2.trans (mul_le_mul_of_nonneg_left hp hq.le)).trans_eq (by dsimp [L₁]; ring)
  have hF := (gaussian_heat_horizon hG hb hB hT hG₀ hGb hs.2 y).trans
    (mul_le_mul_of_nonneg_left (hg β₂ (min_le_right _ _)) hB)
  have he : Real.exp (M*s) ≤ Real.exp (M*T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hM)
  have hH' : |H (s,y)| ≤ L₂*Real.exp (-β*(y-c)^2) := by
    rw [abs_of_nonneg (hH.nonneg _ _)]
    have h := physical_screen_le_exp_free W hq ha hζ htilt hA hV hH hG hG₀
      (fun z => by
        rw [abs_of_nonneg (hG₀ z)]
        exact (hGb z).trans (mul_le_of_le_one_right hB
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))))) hs₀ y
    exact (h.trans (mul_le_mul he (mul_le_mul_of_nonneg_left hF htilt.le)
      (mul_nonneg htilt.le (heatFlow_nonneg_of_nonneg hG₀ s y)) (Real.exp_pos _).le)).trans_eq
      (by dsimp [L₂]; ring)
  have hD := signed_zero_kernel_heat_comparison W (hV.1.sub hH.measurable) hs₀
    (fun r hr z => signed_screen_potential_cap hq ha hζ htilt.le hA hV hH hr z) c y
  have hD₀ := (mul_nonneg (heatKernel_nonneg s (y-c)) (Real.exp_pos _).le).trans hD.1
  have hD' : finitePointSourceKilledHeatKernel (V-H) 0 s c y ≤ L₃*Real.exp (-β*(y-c)^2) := by
    have he' : Real.exp (2*K*Real.sqrt s) ≤ Real.exp (2*K*Real.sqrt T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) (by positivity))
    exact (hD.2.trans (mul_le_mul hp he' (Real.exp_pos _).le (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le))).trans_eq
      (by dsimp [L₃]; ring)
  refine ⟨((abs_sub _ _).trans (add_le_add hv hH')).trans ?_, ⟨hD₀,hD'.trans ?_⟩⟩
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL₃) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hL₁ hL₂)) (Real.exp_pos _).le

/-- The common spatial bound used by the signed backward drift and
bracket. It bounds the actual tests, the squared potential and the
absolute mixed product, with the weight-one integrability required by
the tempered path topology. -/
theorem signed_backward_weighted_spatial_bound {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b B ε T : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    (hε : 0 < ε) (hεT : ε ≤ T)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y) (hGb : ∀ y, G y ≤ B*Real.exp (-b*(y-c)^2)) :
    ∃ e : ℝ → ℝ, Integrable (fun y => Real.exp |y| * e y) ∧
      ∀ s ∈ Icc ε T, ∀ y,
      let v := (V-H) (s,y)
      let d := finitePointSourceKilledHeatKernel (V-H) 0 s c y
      |v| ≤ e y ∧ d ∈ Icc 0 (e y) ∧ v^2 ≤ e y ∧ |v*d| ≤ e y := by
  obtain ⟨L, β, hL, hβ, h⟩ := signed_positive_lag_spatial_majorant W hq ha hζ htilt hA hb hB hε hεT
    hV hH hG hG₀ hGb
  let φ (y : ℝ) := Real.exp (-β*(y-c)^2)
  let e (y : ℝ) := (L+L^2)*φ y
  have hi : Integrable (fun y => Real.exp |y| * e y) := by
    have hEq (y : ℝ) : Real.exp |y| * e y = (L+L^2)*(Real.exp |y| * φ y) := by
      dsimp [e]; ring
    simp_rw [hEq]
    exact (gaussian_weight_integrable hβ c).const_mul _
  refine ⟨e,hi,fun s hs y => ?_⟩
  obtain ⟨hv,hd⟩ := h s hs y
  have hφ₀ : 0 ≤ φ y := (Real.exp_pos _).le
  have hφ : φ y ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (sq_nonneg _))
  have hLe : L*φ y ≤ e y := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hφ₀
  have hSq : (L*φ y)^2 ≤ e y := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_of_le_one_right hφ₀ hφ])
      (sq_nonneg L)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) hφ₀)
  refine ⟨hv.trans hLe,⟨hd.1,hd.2.trans hLe⟩, ?_,?_⟩
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans hSq
  · rw [abs_mul,abs_of_nonneg hd.1]
    exact (mul_le_mul hv hd.2 hd.1 (mul_nonneg hL hφ₀)).trans (by rw [← pow_two]; exact hSq)

/-- The actual positive-lag signed tests supply the adapted continuous
density envelope for the backward-pair localization. The slab in
backward time ends at `T - ε`. -/
theorem signed_backward_weighted_density_envelope
    {Ξ Ω : Type*} [MeasurableSpace Ξ] [m₀ : MeasurableSpace Ω] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    (F : Filtration ℝ m₀) (U : ℝ → Ω → WeightedProfile)
    (hUm : ∀ r (z : ℚ), Measurable[F r] (fun ω => U r ω (z:ℝ)))
    (hUc : ∀ ω, Continuous (fun r => U r ω))
    {q c a ζ tilt A b B ε T : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    (hε : 0 < ε) (hεT : ε ≤ T)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y) (hGb : ∀ y, G y ≤ B*Real.exp (-b*(y-c)^2)) :
    let v := fun r y => (V-H) (T-r,y)
    let d := fun r y => finitePointSourceKilledHeatKernel (V-H) 0 (T-r) c y
    ∃ E : ℝ → Ω → ℝ, Adapted F E ∧ (∀ ω, Continuous (fun r => E r ω)) ∧
      ∀ r ∈ Icc 0 (T-ε), ∀ ω,
        (∫ y, v r y^2 * fieldValue (U r ω) y) ∈ Icc 0 (E r ω) ∧
        |∫ y, (v r y*d r y)*fieldValue (U r ω) y| ≤ E r ω := by
  let v := fun r y => (V-H) (T-r,y)
  let d := fun r y => finitePointSourceKilledHeatKernel (V-H) 0 (T-r) c y
  obtain ⟨e,he,h⟩ := signed_backward_weighted_spatial_bound W hq ha hζ htilt hA hb hB
    hε hεT hV hH hG hG₀ hGb
  have hLag (r : ℝ) (hr : r ∈ Icc 0 (T-ε)) : T-r ∈ Icc ε T :=
    ⟨by linarith only [hr.2],sub_le_self _ hr.1⟩
  have hmeas (r : ℝ) (hr : r ∈ Icc 0 (T-ε)) : Measurable (v r) ∧ Measurable (d r) := by
    refine ⟨(hV.1.sub hH.measurable).comp ((measurable_const (a := T-r)).prodMk measurable_id),?_⟩
    have hd := measurable_perturbed_screen_kernelOn W hq ha hζ htilt.le hA hV hH
      (measurable_const (a := (0:ℝ))) (measurable_const (a := T-r))
      (measurable_const (a := c)) (measurable_id (α := ℝ))
    simpa only [d,kernelOn_eq le_rfl (hε.trans_le (hLag r hr).1)] using hd
  have hbd : ∀ r ∈ Icc 0 (T-ε), ∀ y, v r y^2 ≤ e y ∧ |v r y*d r y| ≤ e y :=
    fun r hr y => (h (T-r) (hLag r hr) y).2.2
  exact ⟨fun r ω => (∫ y, Real.exp |y| * e y)*‖U r ω‖,
    weighted_backward_envelope F U hUm hUc hmeas he le_rfl hbd⟩

end SBM.SelectionSignedBackwardSpatialBound
