import SBM.SelectionPhysicalScreenFeynmanKac
import SBM.PointMassHeatRestart

open MeasureTheory Set

namespace SBM.SelectionSignedScreenKernelRestart

open SBM SBM.SelectionFiniteKernelComparison SBM.SelectionScreenedVariance
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionTerminalScreenPairing

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

private theorem invSqrt_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r : ℝ => (Real.sqrt r)⁻¹) (Ioo 0 s) :=
  (integrableOn_invSqrt_pos hs.le).mono_set (Ioo_subset_Ioo_left le_rfl)

private theorem integral_invSqrt_scaled {s : ℝ} (hs : 0 < s) (B : ℝ) :
    (∫ r in Ioo 0 s, B * (Real.sqrt r)⁻¹) = 2*B*Real.sqrt s := by
  rw [integral_const_mul, integral_invSqrt_pos hs.le]
  ring

/-- The actual zero-start signed kernel has a uniform relative
small-time heat-kernel bound on both sides. -/
theorem signed_zero_kernel_heat_comparison (W : PhysicalBridgeDrivingLaw ν)
    {U : ℝ × ℝ → ℝ} (hU : Measurable U) {B s : ℝ}
    (hs : 0 < s)
    (hcap : ∀ r > 0, ∀ x, |U (r,x)| ≤ B*(Real.sqrt r)⁻¹) (y x : ℝ) :
    let K := finitePointSourceKilledHeatKernel U 0 s y x
    let δ := 2*B*Real.sqrt s
    heatKernel s (x-y)*Real.exp (-δ) ≤ K ∧ K ≤ heatKernel s (x-y)*Real.exp δ := by
  let γ := physicalBridgePath W 0 s y x
  let C (ω : Ξ) := ∫ r in Ioo 0 s, U (r,γ ω r)
  let f (r : ℝ) := B*(Real.sqrt r)⁻¹
  have hfi : IntegrableOn f (Ioo 0 s) := (invSqrt_integrable hs).const_mul B
  have hm : Measurable C := by
    have h := hU.comp (measurable_snd.prodMk (measurable_physicalBridgePath W 0 s y x))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hc (ω : Ξ) : |C ω| ≤ 2*B*Real.sqrt s := by
    have hb (r : ℝ) (hr : r ∈ Ioo 0 s) : |U (r,γ ω r)| ≤ f r := hcap r hr.1 _
    have hmi := hU.comp (measurable_id.prodMk (continuous_physicalBridgePath W 0 s y x ω).measurable)
    have hI : IntegrableOn (fun r => U (r,γ ω r)) (Ioo 0 s) :=
      hfi.mono' hmi.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
        (Real.norm_eq_abs _).trans_le (hb r hr))
    refine (abs_integral_le_integral_abs.trans (setIntegral_mono_on hI.abs hfi measurableSet_Ioo hb)).trans_eq ?_
    exact integral_invSqrt_scaled hs B
  have hPoint (ω : Ξ) :
      Real.exp (-(2*B*Real.sqrt s)) ≤ Real.exp (-C ω) ∧
        Real.exp (-C ω) ≤ Real.exp (2*B*Real.sqrt s) := by
    have h := abs_le.mp (hc ω)
    exact ⟨Real.exp_le_exp.mpr (by linarith [h.2]), Real.exp_le_exp.mpr (by linarith [h.1])⟩
  have hi : Integrable (fun ω => Real.exp (-C ω)) ν :=
    (integrable_const (Real.exp (2*B*Real.sqrt s))).mono' hm.neg.exp.aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hPoint ω).2)
  have hL := integral_mono (integrable_const _) hi (fun ω => (hPoint ω).1)
  have hR := integral_mono hi (integrable_const _) (fun ω => (hPoint ω).2)
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hL hR
  dsimp only
  rw [finitePointSourceKilledHeatKernel_eq_physicalBridgeWeight W hU hs hfi
    (fun r hr => hcap r hr.1), sub_zero]
  have hk := heatKernel_nonneg s (x-y)
  exact ⟨mul_le_mul_of_nonneg_left hL hk, mul_le_mul_of_nonneg_left hR hk⟩

/-- Uniform relative error of the signed bridge kernel at its point-mass
endpoint, with an explicit coefficient tending to zero. -/
theorem signed_zero_kernel_heat_error (W : PhysicalBridgeDrivingLaw ν)
    {U : ℝ × ℝ → ℝ} (hU : Measurable U) {B s : ℝ}
    (hB : 0 ≤ B) (hs : 0 < s)
    (hcap : ∀ r > 0, ∀ x, |U (r,x)| ≤ B*(Real.sqrt r)⁻¹) (y x : ℝ) :
    |finitePointSourceKilledHeatKernel U 0 s y x - heatKernel s (x-y)| ≤
      (Real.exp (2*B*Real.sqrt s)-1)*heatKernel s (x-y) := by
  let δ := 2*B*Real.sqrt s
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hc := signed_zero_kernel_heat_comparison W hU hs hcap y x
  change heatKernel s (x-y)*Real.exp (-δ) ≤ _ ∧ _ ≤ heatKernel s (x-y)*Real.exp δ at hc
  have hunit : 1-Real.exp (-δ) ≤ Real.exp δ-1 := by
    have h := Real.one_le_exp hδ
    have hp := sq_nonneg (Real.exp δ-1)
    have he : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have hM : (1-Real.exp (-δ))*Real.exp δ ≤ (Real.exp δ-1)*Real.exp δ := by
      nlinarith only [hp, he]
    exact le_of_mul_le_mul_right hM (Real.exp_pos _)
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_right hunit (heatKernel_nonneg s (x-y))
    nlinarith only [h,hc.1]
  · nlinarith only [hc.2]

/-- Restart the zero-start point-mass kernel for a possibly signed
killing potential. The source has an integrable Gaussian envelope, so
the existing point-mass restart theorem applies to the actual series. -/
theorem signed_zero_kernel_restart (W : PhysicalBridgeDrivingLaw ν)
    {U : ℝ × ℝ → ℝ} (hU : Measurable U) {B a s : ℝ}
    (hB : 0 ≤ B) (ha : 0 < a) (has : a < s)
    (hcap : ∀ r > 0, ∀ x, |U (r,x)| ≤ B*(Real.sqrt r)⁻¹) (y x : ℝ) :
    let D (p : ℝ × ℝ) := kernelOn U 0 p.1 y p.2
    D (s,x) = heatFlow (fun z => D (a,z)) (s-a) x +
      heatDuhamel (fun p => -(U p * D p)) a s x := by
  let D (p : ℝ × ℝ) := kernelOn U 0 p.1 y p.2
  let g (p : ℝ × ℝ) := -(U p * D p)
  let E := Real.exp (2*B*Real.sqrt s)
  have hs := ha.trans has
  have hD : Measurable D := measurable_kernelOn W hU hcap measurable_const measurable_fst
    measurable_const measurable_snd
  have hg : Measurable g := (hU.mul hD).neg
  have hSource (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) :
      |g (r,z)| ≤ ((B*E)*(Real.sqrt r)⁻¹) * heatKernel (r-0) (z-y) := by
    have hh := signed_zero_kernel_heat_comparison W hU hr.1 hcap y z
    have hpos : 0 ≤ D (r,z) := by
      dsimp [D]
      rw [kernelOn_eq le_rfl hr.1]
      exact (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le).trans hh.1
    have hu : D (r,z) ≤ E * heatKernel r (z-y) := by
      dsimp [D]
      rw [kernelOn_eq le_rfl hr.1, mul_comm E]
      refine hh.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (heatKernel_nonneg _ _))
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2.le) (by positivity)
    dsimp [g]
    rw [abs_neg, abs_mul, abs_of_nonneg hpos, sub_zero]
    exact (mul_le_mul (hcap r hr.1 z) hu hpos
      (mul_nonneg hB (inv_nonneg.mpr (Real.sqrt_nonneg _)))).trans_eq (by ring)
  have hEq (r : ℝ) (hr : 0 < r) (z : ℝ) :
      D (r,z) = heatKernel (r-0) (z-y) + heatDuhamel g 0 r z := by
    have hh := pointMassHeatSeries_zero_time_mild (A := -U) hU.neg hB
      (fun t ht z => by simpa only [Pi.neg_apply,abs_neg,div_eq_mul_inv] using hcap t ht z) hr y z
    rw [show D (r,z) = pointMassHeatSeries (-U) 0 y r z by
      simp only [D,kernelOn_eq le_rfl hr,finitePointSourceKilledHeatKernel]]
    rw [hh,sub_zero]
    congr 1
    unfold heatDuhamel
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    refine congrArg (fun f : ℝ → ℝ => heatFlow f (r-t) z) ?_
    funext w
    simp only [g,D,Pi.neg_apply,kernelOn_eq le_rfl ht.1,finitePointSourceKilledHeatKernel,neg_mul]
  exact pointMass_mild_restart hg ha has ((invSqrt_integrable hs).const_mul (B*E))
    hSource (hEq a ha) (hEq s hs) x


/-- A uniform-in-space bound for the constructed perturbation down to
time zero, also retaining the decay as time grows. -/
theorem screen_perturbation_abs_le_shift
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {a ζ c tilt A : ℝ}
    (ha : 0 < a) (hζ : 0 ≤ ζ) (htilt : 0 ≤ tilt) (hA : 0 ≤ A)
    (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A) {r : ℝ}
    (hr : 0 ≤ r) (z : ℝ) :
    |H (r,z)| ≤ A*tilt*(a+r)⁻¹ := by
  have ht : 0 < a+r := add_pos_of_pos_of_nonneg ha hr
  have hratio : a^ζ/(a+r)^ζ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos ht _)).mpr
    (Real.rpow_le_rpow ha.le (le_add_of_nonneg_right hr) hζ)
  have he : a^ζ*(a+r)^(-(1+ζ)) = (a^ζ/(a+r)^ζ)*(a+r)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_one, mul_inv_rev, div_eq_mul_inv]
    ring
  rw [abs_of_nonneg (hH.nonneg r z)]
  refine (hH.envelope r hr z).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA htilt))
  exact (screenWeight_le_time ha hr hζ).trans (he.trans_le (mul_le_of_le_one_left
    (inv_nonneg.mpr ht.le) hratio))

/-- The signed killing profile retains the initial inverse-square-root
bound. The constant is explicit and independent of the terminal time. -/
theorem signed_screen_potential_cap
    {q a ζ c tilt A : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hζ : 0 ≤ ζ) (htilt : 0 ≤ tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |(V-H) (r,z)| ≤ (q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹)*(Real.sqrt r)⁻¹ := by
  have hm : Real.sqrt a * Real.sqrt r ≤ a+r := by
    calc
      _ ≤ Real.sqrt (a+r)*Real.sqrt (a+r) := mul_le_mul
        (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)
  have hinv : (a+r)⁻¹ ≤ (Real.sqrt a)⁻¹*(Real.sqrt r)⁻¹ := by
    rw [← mul_inv]
    exact (inv_le_inv₀ (by positivity : 0 < a+r)
      (by positivity : 0 < Real.sqrt a * Real.sqrt r)).mpr hm
  have hh := (screen_perturbation_abs_le_shift ha hζ htilt hA hH hr.le z).trans
    (mul_le_mul_of_nonneg_left hinv (mul_nonneg hA htilt))
  exact ((abs_sub _ _).trans (add_le_add (point_source_invSqrt_envelope hq.le hV hr z) hh)).trans_eq (by ring)

/-- The actual signed derivative kernel is initialized by the heat
kernel with an explicit relative error and has the free mild restart
with its signed killing source. -/
theorem physical_signed_screen_kernel_restart (W : PhysicalBridgeDrivingLaw ν)
    {q a ζ c tilt A : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hζ : 0 ≤ ζ) (htilt : 0 ≤ tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    {b s : ℝ} (hb : 0 < b) (hbs : b < s) (x : ℝ) :
    let U := V-H
    let D (p : ℝ × ℝ) := kernelOn U 0 p.1 c p.2
    let B := q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹
    D (s,x) = heatFlow (fun z => D (b,z)) (s-b) x +
      heatDuhamel (fun p => -(U p * D p)) b s x ∧
    |D (s,x)-heatKernel s (x-c)| ≤ (Real.exp (2*B*Real.sqrt s)-1)*heatKernel s (x-c) := by
  have hB : 0 ≤ q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹ := by unfold kernelConstant; positivity
  have hcap := fun r hr z => signed_screen_potential_cap hq ha hζ htilt hA hV hH (r := r) hr z
  exact ⟨signed_zero_kernel_restart W (hV.1.sub hH.measurable) hB hb hbs hcap c x,
    by simpa only [kernelOn_eq le_rfl (hb.trans hbs)] using
      signed_zero_kernel_heat_error W (hV.1.sub hH.measurable) hB (hb.trans hbs) hcap c x⟩


/-- The original point-source profile has a uniform relative heat
error at its atom. The absorption term is bounded directly by the
Gaussian convolution and the integrable inverse-square-root factor. -/
theorem point_source_relative_heat_error
    {q c s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) {V : ℝ × ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (x : ℝ) :
    |V (s,x)-q*heatKernel s (x-c)| ≤
      (q^2*kernelConstant*Real.sqrt s)*heatKernel s (x-c) := by
  let b (r : ℝ) := (q^2*kernelConstant)*(Real.sqrt r)⁻¹
  have hSource (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) :
      |V (r,z)^2| ≤ b r*heatKernel (r-0) (z-c) := by
    obtain ⟨h₀,h₁⟩ := hV.2.1 r hr.1 z
    have h₂ := (le_abs_self _).trans (point_source_invSqrt_envelope hq hV hr.1 z)
    rw [abs_of_nonneg (sq_nonneg _),sq,sub_zero]
    exact (mul_le_mul h₂ h₁ h₀ (by unfold kernelConstant; positivity)).trans_eq (by dsimp [b]; ring)
  have h := abs_heatDuhamel_le_pointMassEnvelope (hV.1.pow_const 2)
    ((invSqrt_integrable hs).const_mul (q^2*kernelConstant)) hSource x
  rw [integral_invSqrt_scaled hs, sub_zero] at h
  rw [hV.mild hq hs x, sub_sub_cancel_left, abs_neg, abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1/2:ℝ))).trans_eq (by ring)

end SBM.SelectionSignedScreenKernelRestart
