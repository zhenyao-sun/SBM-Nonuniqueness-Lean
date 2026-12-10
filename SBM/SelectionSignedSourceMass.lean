import SBM.SelectionSourceRescale
import SBM.SelectionSourceTruncation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set

namespace SBM.SelectionSignedSourceMass

open SBM.SelectionSourceBudget SBM.SelectionSourceTruncation

/-- The tilt parameter in the stopped construction. -/
noncomputable def tilt (D : ℝ) : ℝ := 1 / (2 * D)

/-- The denominator of the drift before stopping. -/
noncomputable def denominator (e ell a C : ℝ) : ℝ := 1 + e * ell * C / a

/-- The drift times the diffusion coefficient, with the bump and coefficient
combined in the source rate `G`. It is zero after stopping. -/
noncomputable def stoppedSource (e ell a C v τ G : ℝ) : ℝ :=
  if v ≤ τ then e * (ell / a) * G / denominator e ell a C else 0

theorem denominator_bounds {e D a C : ℝ} (he : |e| = 1) (hD : 0 < D) (ha : 0 < a)
    (hC : |C| ≤ D * a) :
    1 / 2 ≤ denominator e (tilt D) a C ∧ denominator e (tilt D) a C ≤ 3 / 2 := by
  have htilt : 0 ≤ tilt D := by unfold tilt; positivity
  have hmul : tilt D * D = 1 / 2 := by unfold tilt; field_simp
  have h : |e * tilt D * C / a| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_mul, he, one_mul, abs_of_nonneg htilt, abs_of_pos ha]
    apply (div_le_iff₀ ha).2
    calc
      tilt D * |C| ≤ tilt D * (D * a) := mul_le_mul_of_nonneg_left hC htilt
      _ = (1 / 2) * a := by rw [← mul_assoc, hmul]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold denominator
  exact ⟨by linarith, by linarith⟩

/-- The stopped density loses its denominator on the active set. The
condition is only imposed where that denominator is used. -/
theorem stoppedDensity_mul_signedSource {e ell a v τ G : ℝ} (C : ℝ → ℝ)
    (he : e ^ 2 = 1) (hden : v ≤ τ → denominator e ell a (C v) ≠ 0) :
    denominator e ell a (C (min v τ)) * (e * stoppedSource e ell a (C v) v τ G) =
      (ell / a) * (if v ≤ τ then G else 0) := by
  by_cases hv : v ≤ τ
  · rw [min_eq_left hv, stoppedSource, if_pos hv, if_pos hv]
    calc
      _ = denominator e ell a (C v) *
          ((e ^ 2 * (ell / a) * G) / denominator e ell a (C v)) := by ring
      _ = _ := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hden hv), he, one_mul]
  · simp [stoppedSource, hv]

/-- A stopped path with Brownian coordinate below its threshold admits
the pointwise variation bound used for integrability of the actual drift. -/
theorem abs_stoppedSource_le {e D a C v τ G : ℝ} (he : |e| = 1) (hD : 0 < D)
    (ha : 0 < a) (hC : v ≤ τ → |C| ≤ D * a) :
    |stoppedSource e (tilt D) a C v τ G| ≤
      (2 * tilt D / a) * (if v ≤ τ then |G| else 0) := by
  by_cases hv : v ≤ τ
  · have hb := (denominator_bounds he hD ha (hC hv)).1
    have hp : 0 < denominator e (tilt D) a C := by linarith
    have htilt : 0 ≤ tilt D / a := by unfold tilt; positivity
    rw [stoppedSource, if_pos hv, if_pos hv, abs_div, abs_mul, abs_mul, he, one_mul,
      abs_of_nonneg htilt, abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    have hscale : 0 ≤ 2 * tilt D / a := by unfold tilt; positivity
    have h := mul_le_mul_of_nonneg_left hb (mul_nonneg hscale (abs_nonneg G))
    convert h using 1
    ring
  · simp [stoppedSource, hv]

/-- Integrability of the stopped source from the integrable unweighted
rate and localization of the denominator. The measurability input is
for the stopped source on the measure space being used. -/
theorem stoppedSource_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {e D a : ℝ} {C v τ G : Ω → ℝ} (he : |e| = 1) (hD : 0 < D) (ha : 0 < a)
    (hG : Integrable G μ)
    (hC : ∀ᵐ ω ∂μ, v ω ≤ τ ω → |C ω| ≤ D * a)
    (hF : AEStronglyMeasurable (fun ω => stoppedSource e (tilt D) a (C ω) (v ω) (τ ω) (G ω)) μ) :
    Integrable (fun ω => stoppedSource e (tilt D) a (C ω) (v ω) (τ ω) (G ω)) μ := by
  refine (hG.abs.const_mul (2 * tilt D / a)).mono' hF ?_
  filter_upwards [hC] with ω hω
  rw [Real.norm_eq_abs]
  refine (abs_stoppedSource_le he hD ha hω).trans ?_
  exact mul_le_mul_of_nonneg_left (by split <;> simp) (by unfold tilt; positivity)

/-- The localized rate cap gives exactly `m` as the pathwise variation cap. -/
theorem stoppedSource_variation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {e D m : ℝ} {C v τ G : Ω → ℝ} (he : |e| = 1) (hD : 0 < D) (hm : 0 < m)
    (hG : Integrable (fun ω => if v ω ≤ τ ω then |G ω| else 0) μ)
    (hF : Integrable (fun ω => stoppedSource e (tilt D) (Real.sqrt m) (C ω) (v ω) (τ ω) (G ω)) μ)
    (hC : ∀ᵐ ω ∂μ, v ω ≤ τ ω → |C ω| ≤ D * Real.sqrt m)
    (hcap : (∫ ω, (if v ω ≤ τ ω then |G ω| else 0) ∂μ) ≤ D * (m * Real.sqrt m)) :
    (∫ ω, |stoppedSource e (tilt D) (Real.sqrt m) (C ω) (v ω) (τ ω) (G ω)| ∂μ) ≤ m := by
  have hs := Real.sqrt_pos.mpr hm
  have htilt : 0 ≤ 2 * tilt D / Real.sqrt m := by unfold tilt; positivity
  have h := integral_mono_ae hF.abs (hG.const_mul (2 * tilt D / Real.sqrt m))
    (hC.mono fun _ hω => abs_stoppedSource_le he hD hs hω)
  rw [integral_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hcap htilt).trans_eq ?_)
  unfold tilt
  field_simp [hD.ne', hs.ne']

/-- The scalar drift factor is constant in the spatial integral. This
identifies the marginal density test for the signed space-time source. -/
theorem integral_stoppedSource_space (e ell a C v τ : ℝ) (g : ℝ → ℝ) :
    (∫ y, stoppedSource e ell a C v τ (g y)) =
      stoppedSource e ell a C v τ (∫ y, g y) := by
  by_cases hv : v ≤ τ
  · simp only [stoppedSource, if_pos hv, integral_div, integral_const_mul]
  · simp [stoppedSource, hv]

/-- The spatial absolute variation also factors when the unweighted
spatial rate is nonnegative. -/
theorem integral_abs_stoppedSource_space (e ell a C v τ : ℝ) {g : ℝ → ℝ}
    (hg : ∀ y, 0 ≤ g y) :
    (∫ y, |stoppedSource e ell a C v τ (g y)|) =
      |stoppedSource e ell a C v τ (∫ y, g y)| := by
  have hgint : 0 ≤ ∫ y, g y := integral_nonneg hg
  by_cases hv : v ≤ τ
  · simp only [stoppedSource, if_pos hv, abs_div, abs_mul,
      abs_of_nonneg (hg _), integral_div, integral_const_mul,
      abs_of_nonneg hgint]
  · simp [stoppedSource, hv]

/-- The unsigned spatial rate for the archived bump and regularized field. -/
noncomputable def proposalRate (m x η : ℝ) (V : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ y, sourceBump m x w y * SBM.regularizedCoeff η (V (v, y))

theorem proposalRate_nonneg {m : ℝ} (hm : 0 ≤ m) (x η : ℝ) (V : ℝ × ℝ → ℝ) {w : ℝ → ℝ}
    (hw : ∀ y, 0 ≤ w y) (v : ℝ) :
    0 ≤ proposalRate m x η V w v :=
  integral_nonneg fun _ => mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hm _) (hw _)) (SBM.regularizedCoeff_nonneg _ _)

/-- Normalized full-interval mass. The denominator is the space-time
Jacobian of the archived parabolic rescaling. -/
noncomputable def normalizedMass (m s : ℝ) (G : ℝ → ℝ) : ℝ :=
  (m * Real.sqrt m)⁻¹ * ∫ v in s..s + m, G v

theorem normalizedMass_rescaled {m : ℝ} (hm : 0 < m) (s x η : ℝ)
    (V : ℝ × ℝ → ℝ) (w : ℝ → ℝ) :
    normalizedMass m s (proposalRate m x η V w) =
      ∫ r in (0 : ℝ)..1, ∫ y, w y *
        SBM.regularizedCoeff (η / Real.sqrt m) (rescaledField m s x V r y) := by
  have hpow : m ^ (-(3 / 2 : ℝ)) = (m * Real.sqrt m)⁻¹ := by
    rw [Real.rpow_neg hm.le]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm, Real.rpow_one, ← Real.sqrt_eq_rpow]
  simpa only [normalizedMass, proposalRate, hpow] using normalized_source_integral_rescale hm s x η V w

/-- The clamped first time in a set of threshold hits. The empty-set
case represents an infinite hitting time before clamping. -/
noncomputable def clampedFirstHit (endTime : ℝ) (hits : Set ℝ) : ℝ := by
  classical
  exact if hits.Nonempty then min endTime (sInf hits) else endTime

theorem clampedFirstHit_spec {s endTime : ℝ} (hle : s ≤ endTime)
    {hits : Set ℝ} (hsub : hits ⊆ Icc s endTime) :
    clampedFirstHit endTime hits ∈ Icc s endTime ∧
      (∀ v ∈ hits, clampedFirstHit endTime hits ≤ v) ∧
      (clampedFirstHit endTime hits < endTime → hits.Nonempty) := by
  classical
  by_cases hex : hits.Nonempty
  · rw [clampedFirstHit, if_pos hex]
    have hb : BddBelow hits := ⟨s, fun _ hv => (hsub hv).1⟩
    exact ⟨⟨le_min hle (le_csInf hex fun _ hv => (hsub hv).1), min_le_left _ _⟩,
      fun v hv => (min_le_right _ _).trans (csInf_le hb hv), fun _ => hex⟩
  · rw [clampedFirstHit, if_neg hex]
    exact ⟨⟨hle, le_rfl⟩, fun v hv => (hex ⟨v, hv⟩).elim, fun h => (lt_irrefl _ h).elim⟩

/-- For continuous threshold tests the weak caps hold up to and
including the clamped first hit. This is the pathwise localization
needed both for the denominator and for the variation cap. -/
theorem clampedFirstHit_caps {s endTime d b : ℝ} {C A : ℝ → ℝ}
    (hle : s ≤ endTime) (hC : ContinuousOn C (Icc s endTime))
    (hA : ContinuousOn A (Icc s endTime)) (hCs : |C s| ≤ d) (hAs : A s ≤ b) :
    ∀ v ∈ Icc s (clampedFirstHit endTime {r ∈ Icc s endTime | d ≤ |C r| ∨ b ≤ A r}),
      |C v| ≤ d ∧ A v ≤ b := by
  let hits := {r ∈ Icc s endTime | d ≤ |C r| ∨ b ≤ A r}
  let τ := clampedFirstHit endTime hits
  have hspec := clampedFirstHit_spec hle (hits := hits) (fun _ hr => hr.1)
  have hsub : Icc s τ ⊆ Icc s endTime := Icc_subset_Icc_right hspec.1.2
  have hbefore (v : ℝ) (hv : v ∈ Ico s τ) : |C v| ≤ d ∧ A v ≤ b := by
    have hn : ¬ (d ≤ |C v| ∨ b ≤ A v) := fun h =>
      (not_le_of_gt hv.2) (hspec.2.1 v ⟨hsub ⟨hv.1, hv.2.le⟩, h⟩)
    exact ⟨le_of_lt (lt_of_not_ge fun h => hn (Or.inl h)),
      le_of_lt (lt_of_not_ge fun h => hn (Or.inr h))⟩
  change ∀ v ∈ Icc s τ, _
  intro v hv
  by_cases h : s = τ
  · have hvs : v = s := le_antisymm (hv.2.trans_eq h.symm) hv.1
    simpa [hvs] using And.intro hCs hAs
  · have hclosure : closure (Ico s τ) = Icc s τ := closure_Ico h
    have hlim : v ∈ closure (Ico s τ) := hclosure.symm ▸ hv
    have hsub' : Ico s τ ⊆ Icc s endTime := fun _ hr => hsub ⟨hr.1, hr.2.le⟩
    exact ⟨ContinuousWithinAt.closure_le hlim ((hC v (hsub hv)).abs.mono hsub')
      continuousWithinAt_const (fun r hr => (hbefore r hr).1),
      ContinuousWithinAt.closure_le hlim ((hA v (hsub hv)).mono hsub')
        continuousWithinAt_const (fun r hr => (hbefore r hr).2)⟩

/-- The stopping rule with the archived Brownian and cumulative
source thresholds. -/
noncomputable def sourceStopTime (m s D : ℝ) (C G : ℝ → ℝ) : ℝ :=
  clampedFirstHit (s + m) {r ∈ Icc s (s + m) |
    D * Real.sqrt m ≤ |C r| ∨ D * (m * Real.sqrt m) ≤ ∫ v in s..r, G v}

theorem sourceStopTime_caps {m s D : ℝ} (hm : 0 < m) (hD : 0 < D) {C G : ℝ → ℝ}
    (hC : ContinuousOn C (Icc s (s + m))) (hCs : C s = 0)
    (hG : IntervalIntegrable G volume s (s + m)) :
    ∀ v ∈ Icc s (sourceStopTime m s D C G),
      |C v| ≤ D * Real.sqrt m ∧ (∫ r in s..v, G r) ≤ D * (m * Real.sqrt m) := by
  have hle : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hA : ContinuousOn (fun v => ∫ r in s..v, G r) (Icc s (s + m)) := by
    simpa only [uIcc_of_le hle] using
      (intervalIntegral.continuousOn_primitive_interval' hG (left_mem_uIcc (a := s) (b := s + m)))
  exact clampedFirstHit_caps hle hC hA
    (by rw [hCs, abs_zero]; positivity) (by rw [intervalIntegral.integral_same]; positivity)

/-- The pathwise variation hypothesis of the source budget follows from
the actual clamped stopping rule for a nonnegative spatially integrated rate. -/
theorem sourceStopTime_variation_le {m s D e : ℝ} (hm : 0 < m) (hD : 0 < D)
    (he : |e| = 1) {C G : ℝ → ℝ}
    (hC : ContinuousOn C (Icc s (s + m))) (hCs : C s = 0)
    (hG : IntervalIntegrable G volume s (s + m)) (hG₀ : ∀ v, 0 ≤ G v)
    (hF : AEStronglyMeasurable
      (fun v => stoppedSource e (tilt D) (Real.sqrt m) (C v) v (sourceStopTime m s D C G) (G v))
      (volume.restrict (Ioc s (s + m)))) :
    (∫ v in s..s + m,
      |stoppedSource e (tilt D) (Real.sqrt m) (C v) v (sourceStopTime m s D C G) (G v)|) ≤ m := by
  let τ := sourceStopTime m s D C G
  have hle : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hτ : τ ∈ Icc s (s + m) := (clampedFirstHit_spec hle (fun _ hr => hr.1)).1
  have hcaps := sourceStopTime_caps hm hD hC hCs hG
  have hbound : ∀ᵐ v ∂volume.restrict (Ioc s (s + m)), v ≤ τ → |C v| ≤ D * Real.sqrt m :=
    (ae_restrict_mem measurableSet_Ioc).mono fun v hv hvt => (hcaps v ⟨hv.1.le, hvt⟩).1
  have hGi : Integrable G (volume.restrict (Ioc s (s + m))) := hG.1
  have hactive : (fun v => if v ≤ τ then |G v| else 0) = (Iic τ).indicator G := by
    classical
    ext v
    by_cases hv : v ≤ τ <;> simp [hv, abs_of_nonneg (hG₀ v)]
  have hinter : Iic τ ∩ Ioc s (s + m) = Ioc s τ := by
    ext v
    constructor
    · rintro ⟨hvt, hsv, _⟩
      exact ⟨hsv, hvt⟩
    · rintro ⟨hsv, hvt⟩
      exact ⟨hvt, hsv, hvt.trans hτ.2⟩
  have hcap : (∫ v in Ioc s (s + m), (if v ≤ τ then |G v| else 0)) ≤ D * (m * Real.sqrt m) := by
    rw [hactive, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      hinter, ← intervalIntegral.integral_of_le hτ.1]
    exact (hcaps τ ⟨hτ.1, le_rfl⟩).2
  rw [intervalIntegral.integral_of_le hle]
  exact stoppedSource_variation_le he hD hm (hactive.symm ▸ (hGi.indicator measurableSet_Iic))
    (stoppedSource_integrable he hD (Real.sqrt_pos.mpr hm) hGi hbound hF) hbound hcap

/-- A hit of the cumulative source threshold anywhere in the interval
forces the corresponding normalized full-interval threshold. -/
theorem sourceHit_le_normalizedMass {m s v D : ℝ} {G : ℝ → ℝ}
    (hm : 0 < m) (hv : v ∈ Icc s (s + m))
    (hG₀ : ∀ v, 0 ≤ G v) (hG : IntervalIntegrable G volume s (s + m))
    (hhit : D * (m * Real.sqrt m) ≤ ∫ r in s..v, G r) :
    D ≤ normalizedMass m s G := by
  have hmass := intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
    (ae_of_all _ hG₀) hG
  unfold normalizedMass
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (mul_pos hm (Real.sqrt_pos.mpr hm))).2 (hhit.trans hmass)

/-- The two threshold alternatives give the exact set inclusion needed
for the union estimate. The crossing witness comes from the stopping rule. -/
theorem earlyStop_subset_thresholds {Ω : Type*} {m s D : ℝ} (hm : 0 < m)
    (G C : Ω → ℝ → ℝ) (τ : Ω → ℝ)
    (hG₀ : ∀ ω v, 0 ≤ G ω v)
    (hG : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (hhit : ∀ ω, τ ω < s + m → ∃ v ∈ Icc s (s + m),
      D * Real.sqrt m ≤ |C ω v| ∨ D * (m * Real.sqrt m) ≤ ∫ r in s..v, G ω r) :
    {ω | τ ω < s + m} ⊆
      {ω | ∃ v ∈ Icc s (s + m), D * Real.sqrt m ≤ |C ω v|} ∪
        {ω | D ≤ normalizedMass m s (G ω)} := by
  intro ω hω
  obtain ⟨v, hv, hC | hmass⟩ := hhit ω hω
  · exact Or.inl ⟨v, hv, hC⟩
  · exact Or.inr (sourceHit_le_normalizedMass hm hv (hG₀ ω) (hG ω) hmass)

/-- Instantiate the early-stop inclusion with the clamped stopping rule. -/
theorem sourceStopTime_earlyStop_subset {Ω : Type*} {m s D : ℝ} (hm : 0 < m)
    (C G : Ω → ℝ → ℝ) (hG₀ : ∀ ω v, 0 ≤ G ω v)
    (hG : ∀ ω, IntervalIntegrable (G ω) volume s (s + m)) :
    {ω | sourceStopTime m s D (C ω) (G ω) < s + m} ⊆
      {ω | ∃ v ∈ Icc s (s + m), D * Real.sqrt m ≤ |C ω v|} ∪
        {ω | D ≤ normalizedMass m s (G ω)} := by
  apply earlyStop_subset_thresholds hm G C _ hG₀ hG
  intro ω hω
  have hle : s ≤ s + m := le_add_of_nonneg_right hm.le
  exact (clampedFirstHit_spec hle (fun _ hv => hv.1)).2.2 hω

/-- A through-time law expressed as an equality of pushforwards supplies
the expected test identity used below. The density is evaluated under
the unperturbed measure. -/
theorem expected_test_of_map_withDensity {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure Ω'} {X : Ω' → E} {Y : Ω → E} {ρ : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hρ : AEMeasurable ρ μ) (hρ₀ : 0 ≤ᵐ[μ] ρ)
    (hlaw : Measure.map X ν = Measure.map Y (μ.withDensity (fun ω => ENNReal.ofReal (ρ ω))))
    {f : E → ℝ} (hf : Measurable f) :
    (∫ ω, f (X ω) ∂ν) = ∫ ω, ρ ω * f (Y ω) ∂μ := by
  have hρ' : AEMeasurable (fun ω => ENNReal.ofReal (ρ ω)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hρ
  rw [← integral_map hX.aemeasurable hf.aestronglyMeasurable, hlaw,
    integral_map hY.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hρ'
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hρ₀] with ω hω
  rw [ENNReal.toReal_ofReal hω, smul_eq_mul]

section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The unsigned rate integrated up to the stopping time. -/
noncomputable def stoppedRate (G : Ω → ℝ → ℝ) (τ : Ω → ℝ) (ω : Ω) (v : ℝ) : ℝ :=
  if v ≤ τ ω then G ω v else 0

omit [IsFiniteMeasure μ] in
theorem stoppedRate_integrable {T : Measure ℝ} {G : Ω → ℝ → ℝ} {τ : Ω → ℝ}
    (hτ : Measurable τ) (hG : Integrable (Function.uncurry G) (μ.prod T)) :
    Integrable (Function.uncurry (stoppedRate G τ)) (μ.prod T) := by
  let A : Set (Ω × ℝ) := {p | p.2 ≤ τ p.1}
  have hA : MeasurableSet A := measurableSet_le measurable_snd (hτ.comp measurable_fst)
  classical
  exact (hG.indicator hA).congr (ae_of_all _ fun p => by
    change A.indicator (Function.uncurry G) p = _
    rw [indicator_apply]
    rfl)

/-- The interval expectation under the supplied through-time density identity.
Here `F` is the spatially integrated signed tilted source and `G` is the
spatially integrated unsigned unperturbed rate. -/
theorem signedSource_interval_identity {m s e D : ℝ} (hm : 0 < m) (hD : 0 < D) (he : |e| = 1)
    (G : Ω → ℝ → ℝ) (C : Ω → ℝ → ℝ) (τ : Ω → ℝ) (F : Ω' → ℝ → ℝ)
    (hτ : Measurable τ)
    (hG : Integrable (Function.uncurry G) (μ.prod (volume.restrict (Ioc s (s + m)))))
    (hF : Integrable (Function.uncurry F) (ν.prod (volume.restrict (Ioc s (s + m)))))
    (hC : ∀ᵐ v ∂volume.restrict (Ioc s (s + m)),
      ∀ᵐ ω ∂μ, v ≤ τ ω → |C ω v| ≤ D * Real.sqrt m)
    (hchange : ∀ᵐ v ∂volume.restrict (Ioc s (s + m)), (∫ ω, F ω v ∂ν) =
      ∫ ω, denominator e (tilt D) (Real.sqrt m) (C ω (min v (τ ω))) *
        (e * stoppedSource e (tilt D) (Real.sqrt m) (C ω v) v (τ ω) (G ω v)) ∂μ) :
    (∫ ω, (∫ v in s..s + m, F ω v) ∂ν) =
      (tilt D / Real.sqrt m) * ∫ ω, (∫ v in s..s + m, stoppedRate G τ ω v) ∂μ := by
  have hle : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hs := Real.sqrt_pos.mpr hm
  have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  have heq : ∀ᵐ v ∂volume.restrict (Ioc s (s + m)), (∫ ω, F ω v ∂ν) =
      (tilt D / Real.sqrt m) * ∫ ω, stoppedRate G τ ω v ∂μ := by
    filter_upwards [hC, hchange] with v hCv hchangev
    rw [hchangev, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hCv] with ω hCω
    exact stoppedDensity_mul_signedSource (C ω) he2 (fun hv => by
      have hb := (denominator_bounds he hD hs (hCω hv)).1
      linarith)
  simp_rw [intervalIntegral.integral_of_le hle]
  rw [integral_integral_swap hF, integral_integral_swap (stoppedRate_integrable hτ hG),
    ← integral_const_mul]
  exact integral_congr_ae heq

omit [IsFiniteMeasure μ] in
/-- On a full interval the stopped integral equals the whole source
integral. On the remaining paths its nonnegativity suffices. -/
theorem stoppedRate_expectation_ge {m s : ℝ} (hm : 0 < m) (G : Ω → ℝ → ℝ) (τ : Ω → ℝ)
    (hτ : Measurable τ) (hG₀ : ∀ ω v, 0 ≤ G ω v)
    (hG : Integrable (Function.uncurry G) (μ.prod (volume.restrict (Ioc s (s + m))))) :
    (m * Real.sqrt m) * (∫ ω in {ω | τ ω < s + m}ᶜ, normalizedMass m s (G ω) ∂μ) ≤
      ∫ ω, (∫ v in s..s + m, stoppedRate G τ ω v) ∂μ := by
  let good : Set Ω := {ω | τ ω < s + m}ᶜ
  let mass (ω : Ω) := ∫ v in s..s + m, G ω v
  let stoppedMass (ω : Ω) := ∫ v in s..s + m, stoppedRate G τ ω v
  have hgood : MeasurableSet good := (measurableSet_lt hτ measurable_const).compl
  have hle : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hmass : Integrable mass μ := by
    simpa only [mass, intervalIntegral.integral_of_le hle] using hG.integral_prod_left
  have hstopped : Integrable stoppedMass μ := by
    simpa only [stoppedMass, intervalIntegral.integral_of_le hle] using
      (stoppedRate_integrable hτ hG).integral_prod_left
  have hpoint (ω : Ω) : good.indicator mass ω ≤ stoppedMass ω := by
    by_cases hω : ω ∈ good
    · rw [indicator_of_mem hω]
      apply le_of_eq
      apply intervalIntegral.integral_congr
      intro v hv
      have ht : s + m ≤ τ ω := le_of_not_gt hω
      have hv' : v ≤ s + m := (show v ∈ Icc s (s + m) by simpa [uIcc_of_le hle] using hv).2
      simp [stoppedRate, hv'.trans ht]
    · rw [indicator_of_notMem hω]
      rw [show stoppedMass ω = _ from intervalIntegral.integral_of_le hle]
      exact integral_nonneg fun v => by by_cases hv : v ≤ τ ω <;> simp [stoppedRate, hv, hG₀]
  have hb := integral_mono (hmass.indicator hgood) hstopped hpoint
  rw [integral_indicator hgood] at hb
  change (m * Real.sqrt m) * (∫ ω in good, (m * Real.sqrt m)⁻¹ * mass ω ∂μ) ≤ _
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hm.ne' (Real.sqrt_pos.mpr hm).ne'),
    one_mul]
  exact hb

/-- Combine the second-moment truncation and exact density cancellation.
The moment and density inputs are those of the conditioned interval law. -/
theorem signedSource_mass_lower {m s e D B K c : ℝ}
    (hm : 0 < m) (hD : 0 < D) (he : |e| = 1) (hB : 0 ≤ B)
    (G : Ω → ℝ → ℝ) (C : Ω → ℝ → ℝ) (τ : Ω → ℝ) (F : Ω' → ℝ → ℝ)
    (brownian : Set Ω) (hτ : Measurable τ) (hG₀ : ∀ ω v, 0 ≤ G ω v)
    (hG : Integrable (Function.uncurry G) (μ.prod (volume.restrict (Ioc s (s + m)))))
    (hF : Integrable (Function.uncurry F) (ν.prod (volume.restrict (Ioc s (s + m)))))
    (hC : ∀ᵐ v ∂volume.restrict (Ioc s (s + m)),
      ∀ᵐ ω ∂μ, v ≤ τ ω → |C ω v| ≤ D * Real.sqrt m)
    (hchange : ∀ᵐ v ∂volume.restrict (Ioc s (s + m)), (∫ ω, F ω v ∂ν) =
      ∫ ω, denominator e (tilt D) (Real.sqrt m) (C ω (min v (τ ω))) *
        (e * stoppedSource e (tilt D) (Real.sqrt m) (C ω v) v (τ ω) (G ω v)) ∂μ)
    (hJ : MemLp (fun ω => normalizedMass m s (G ω)) 2 μ)
    (hmean : c ≤ ∫ ω, normalizedMass m s (G ω) ∂μ)
    (hsecond : (∫ ω, normalizedMass m s (G ω) ^ 2 ∂μ) ≤ K)
    (hstop : {ω | τ ω < s + m} ⊆ brownian ∪ {ω | D ≤ normalizedMass m s (G ω)})
    (hBrownian : μ.real brownian ≤ B / D ^ 2)
    (hlarge : 2 * (Real.sqrt K * Real.sqrt (B + K)) ≤ c * D) :
    (tilt D * (c / 2)) * m ≤ ∫ ω, (∫ v in s..s + m, F ω v) ∂ν := by
  have hle : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hJn : ∀ᵐ ω ∂μ, 0 ≤ normalizedMass m s (G ω) := ae_of_all _ fun ω => by
    unfold normalizedMass
    rw [intervalIntegral.integral_of_le hle]
    exact mul_nonneg (by positivity) (integral_nonneg (hG₀ ω))
  have hgood := fullInterval_mass_ge hD hB hJ hJn hmean hsecond
    (measurableSet_lt hτ measurable_const) hstop hBrownian hlarge
  have hstopMass := stoppedRate_expectation_ge hm G τ hτ hG₀ hG
  have hs := Real.sqrt_pos.mpr hm
  have htilt : 0 ≤ tilt D / Real.sqrt m := by unfold tilt; positivity
  rw [signedSource_interval_identity hm hD he G C τ F hτ hG hF hC hchange]
  calc
    _ = (tilt D / Real.sqrt m) * ((m * Real.sqrt m) * (c / 2)) := by
      field_simp [hs.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hgood (by positivity)).trans hstopMass) htilt

end

end SBM.SelectionSignedSourceMass
