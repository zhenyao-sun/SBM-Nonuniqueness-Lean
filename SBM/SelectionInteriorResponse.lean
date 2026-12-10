import SBM.SelectionInteriorCutoff
import SBM.SelectionInteriorSource

open MeasureTheory Set

namespace SBM.SelectionInteriorResponse

open SBM.SelectionAnnularMass SBM.SelectionInteriorSource SBM.SelectionInteriorCutoff
open scoped ENNReal

/-- Cancellation of the size-bias density on a stopped test. The
numerator must vanish whenever the current mass is zero. -/
theorem integral_stopped_ratio {A : Type*} [MeasurableSpace A] {P Q : Measure A}
    {M F : A → ℝ} (hM : Measurable M) (hM₀ : ∀ᵐ p ∂P, 0 ≤ M p)
    {M₀ : ℝ} (hM₀' : 0 < M₀)
    (hQ : Q = P.withDensity (fun p => ENNReal.ofReal (M p / M₀)))
    (hF : ∀ᵐ p ∂P, M p = 0 → F p = 0) :
    (∫ p, F p / M p ∂Q) = (∫ p, F p ∂P) / M₀ := by
  rw [hQ, integral_withDensity_eq_integral_toReal_smul₀
    (hM.div_const M₀).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards [hM₀, hF] with p hp hfp
  rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hp hM₀'.le)]
  by_cases h : M p = 0
  · simp [h, hfp h]
  · field_simp

/-- At a fixed time, the annular generator and the stopping threshold
bound the signed, normalized drift test by the stopped annular mass.
The product measure can account for both space and probability. -/
theorem normalized_generator_le {A : Type*} [MeasurableSpace A] {Q : Measure A}
    {D F M G : A → ℝ} (hD : Integrable D Q) (hD₀ : ∀ᵐ p ∂Q, 0 ≤ D p)
    (hF : Integrable F Q)
    {K q : ℝ} (hK : 0 ≤ K) (hq : 0 < q)
    (hFid : ∀ᵐ p ∂Q, F p = D p * G p / M p)
    (hG : ∀ᵐ p ∂Q, |G p| ≤ K)
    (hM : ∀ᵐ p ∂Q, D p ≠ 0 → q ≤ M p) :
    |∫ p, F p ∂Q| ≤ (K / q) * ∫ p, D p ∂Q := by
  calc
    _ ≤ ∫ p, |F p| ∂Q := by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := Q) F)
    _ ≤ ∫ p, (K / q) * D p ∂Q := by
      refine integral_mono_ae hF.abs (hD.const_mul _) ?_
      filter_upwards [hD₀, hFid, hG, hM] with p hp hfid hg hm
      by_cases hd : D p = 0
      · simp [hfid, hd]
      · have hm' := hq.trans_le (hm hd)
        rw [hfid, abs_div, abs_mul, abs_of_nonneg hp, abs_of_pos hm']
        calc
          _ ≤ D p * K / M p := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hg hp) hm'.le
          _ ≤ D p * K / q := div_le_div_of_nonneg_left (mul_nonneg hp hK) hq (hm hd)
          _ = _ := by ring
    _ = _ := integral_const_mul _ _

/-- Specialization to the actual moving heat test. The annular
restriction of the stopped density is justified by the generator
support derived from the profile. -/
theorem moving_generator_integral_le {A : Type*} [MeasurableSpace A] {Q : Measure A}
    {D F M y : A → ℝ} (hy : Measurable y)
    (hD : Integrable D Q) (hD₀ : ∀ᵐ p ∂Q, 0 ≤ D p) (hF : Integrable F Q)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    (hin : ∀ z : ℝ, |z| < 1 → χ z = 1) (hout : ∀ z : ℝ, 2 < |z| → χ z = 0)
    {K₁ K₂ m θ v q : ℝ} (h₁ : ∀ z, |deriv χ z| ≤ K₁)
    (h₂ : ∀ z, |deriv (deriv χ) z| ≤ K₂) (hθ : 0 ≤ θ) (hθ' : 2 * θ ≤ 1)
    (hh : 0 < m + v) (hh₁ : m + v ≤ 1) (hq : 0 < q)
    (hFid : ∀ᵐ p ∂Q, F p = D p *
      (deriv (fun w => movingCutoff χ m θ w (y p)) v +
        (1 / 2) * deriv (deriv (movingCutoff χ m θ v)) (y p)) / M p)
    (hM : ∀ᵐ p ∂Q, D p ≠ 0 → q ≤ M p) :
    |∫ p, F p ∂Q| ≤ (((2 * θ * K₁ + K₂ / 2) / (m + v)) / q) *
      ∫ p in {p | (m + v) ^ θ ≤ |y p| ∧ |y p| ≤ 2 * (m + v) ^ θ}, D p ∂Q := by
  let I := {p | (m + v) ^ θ ≤ |y p| ∧ |y p| ≤ 2 * (m + v) ^ θ}
  let G := fun p => deriv (fun w => movingCutoff χ m θ w (y p)) v +
    (1 / 2) * deriv (deriv (movingCutoff χ m θ v)) (y p)
  let K := (2 * θ * K₁ + K₂ / 2) / (m + v)
  have hI : MeasurableSet I := (measurableSet_le measurable_const hy.abs).inter
    (measurableSet_le hy.abs measurable_const)
  have hK₁ : 0 ≤ K₁ := (abs_nonneg _).trans (h₁ 0)
  have hK₂ : 0 ≤ K₂ := (abs_nonneg _).trans (h₂ 0)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hgeom (p : A) : |G p| ≤ I.indicator (fun _ => K) p := by
    have h := movingCutoff_generator_le hχ hin hout h₁ h₂ hθ hθ' hh hh₁ (y := y p)
    by_cases hp : p ∈ I
    · rw [indicator_of_mem hp]
      exact h.trans_eq (indicator_of_mem (by exact hp) _)
    · rw [indicator_of_notMem hp]
      exact h.trans_eq (indicator_of_notMem (by exact hp) _)
  rw [← integral_indicator hI]
  refine normalized_generator_le (G := G) (M := M) (hD.indicator hI) ?_ hF hK hq ?_ ?_ ?_
  · exact hD₀.mono fun p hp => indicator_nonneg (fun _ he => hp) p
  · filter_upwards [hFid] with p hp
    change F p = D p * G p / M p at hp
    by_cases h : p ∈ I
    · simpa only [indicator_of_mem h] using hp
    · have hzero : G p = 0 := by
        have H := hgeom p
        rwa [indicator_of_notMem h, abs_nonpos_iff] at H
      simp [hp, indicator_of_notMem h, hzero]
  · exact ae_of_all _ fun p => (hgeom p).trans (indicator_le_self' (fun _ _ => hK) p)
  · filter_upwards [hM] with p hp hD'
    apply hp
    intro h
    exact hD' (by simp [indicator_apply, h])

/-- Integration of the annular generator uses the archive's exponent
exactly. The power is integrable at zero because the interior exponent
is positive. -/
theorem annular_generator_integral_le {G A : ℝ → ℝ} {m t b q B C c : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hc : 0 < c) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hω : 0 < b - q) (hGi : IntegrableOn G (Ioc 0 t))
    (hA : ∀ v ∈ Ioc 0 t, A v ≤ B * (m + v) ^ b)
    (hG : ∀ v ∈ Ioc 0 t, G v ≤ ((C / (m + v)) / (c * (m + v) ^ q)) * A v) :
    (∫ v in Ioc 0 t, G v) ≤ (C * B / (c * (b - q))) * (m + t) ^ (b - q) := by
  let ω := b - q
  let K := C * B / c
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpowi : IntegrableOn (fun v : ℝ => (m + v) ^ (ω - 1)) (Ioc 0 t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [uIcc_of_le ht] at hv
    exact ((Real.continuousAt_rpow_const (m + v) (ω - 1)
      (Or.inl (by linarith [hv.1]))).comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hbound (v : ℝ) (hv : v ∈ Ioc 0 t) : G v ≤ K * (m + v) ^ (ω - 1) := by
    let H := m + v
    have hH : 0 < H := by dsimp [H]; linarith [hv.1]
    calc
      _ ≤ ((C / H) / (c * H ^ q)) * A v := hG v hv
      _ ≤ ((C / H) / (c * H ^ q)) * (B * H ^ b) :=
        mul_le_mul_of_nonneg_left (hA v hv) (by positivity)
      _ = _ := by
        change _ = K * H ^ (ω - 1)
        rw [show ω - 1 = b - q - 1 by rfl, Real.rpow_sub hH, Real.rpow_sub hH, Real.rpow_one]
        dsimp [K]
        ring
  calc
    _ ≤ ∫ v in Ioc 0 t, K * (m + v) ^ (ω - 1) :=
      integral_mono_ae hGi (hpowi.const_mul _) ((ae_restrict_mem measurableSet_Ioc).mono hbound)
    _ ≤ K * ((m + t) ^ ω / ω) := by
      rw [integral_const_mul]
      have h := integral_shifted_power_le hm ht (p := ω - 1) (by dsimp [ω]; linarith)
      rw [sub_add_cancel] at h
      exact mul_le_mul_of_nonneg_left h hK
    _ = _ := by dsimp [K, ω]; rw [div_eq_mul_inv _ (c * _), mul_inv_rev]; ring

/-- Quantitative interior error from the exact stopped weak-test
identity in expectation. The stopped terminal mass is nonnegative,
and the source and generator terms are the size-biased integrals.
The conclusion has the archive's power with explicit constants. -/
theorem interior_response_of_stopped_weak {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {v y χ f : A → ℝ} (hv : Measurable v) (hy : Measurable y)
    (hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {m t θ b q B L C c M₀ terminal other : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (hθ : 0 ≤ θ) (hc : 0 < c) (hq : 0 ≤ q) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hω : 0 < b - q) (hM₀ : 0 < M₀)
    (hV : ∀ᵐ p ∂μ, 0 ≤ v p ∧ v p ≤ t)
    (hsupp : ∀ p, χ p ≠ 0 → |y p| ≤ 2 * (m + v p) ^ θ)
    (hbudget : ∀ u ∈ Icc 0 t,
      μ.real {p | v p ≤ u ∧ |y p| ≤ 2 * (m + u) ^ θ} ≤ B * (m + u) ^ b)
    (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p)
    (hf_le : ∀ᵐ p ∂μ, f p ≤ χ p / (c * (m + v p) ^ q))
    {G Ann : ℝ → ℝ} (hGi : IntegrableOn G (Ioc 0 t))
    (hAnn : ∀ u ∈ Ioc 0 t, Ann u ≤ L * (m + u) ^ b)
    (hG : ∀ u ∈ Ioc 0 t, G u ≤ ((C / (m + u)) / (c * (m + u) ^ q)) * Ann u)
    (hother : 0 ≤ other)
    (hweak : terminal + other =
      M₀ * ((∫ p, f p ∂μ) + ∫ u in Ioc 0 t, G u)) :
    terminal / M₀ ≤ (B * 2 ^ q / (c * (1 - (1 / 2 : ℝ) ^ (b - q))) +
      C * L / (c * (b - q))) * (m + t) ^ (b - q) := by
  have hs := weighted_source_le hv hy hχ hm ht hθ hc hq hB hω hV hsupp hbudget hf hf₀ hf_le
  have hg := annular_generator_integral_le hm ht hc hL hC hω hGi hAnn hG
  calc
    _ ≤ (terminal + other) / M₀ :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hother) hM₀.le
    _ = (∫ p, f p ∂μ) + ∫ u in Ioc 0 t, G u := by rw [hweak]; field_simp
    _ ≤ _ := (add_le_add hs hg).trans_eq (by ring)

end SBM.SelectionInteriorResponse
