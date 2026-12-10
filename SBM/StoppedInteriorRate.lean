import SBM.FrozenSelectedDensityCancellation
import SBM.FrozenWalshCombination
import SBM.SelectionInteriorResponse

open Filter MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- A random stopping graph has zero product measure against time.
In time-integrated estimates the open and closed survival indicators
therefore agree, even when the stopping law has atoms. -/
theorem ae_selected_time_ne_stop {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] {τ : Ω → ℝ} (hτ : Measurable τ) {a t : ℝ} :
    ∀ᵐ r ∂volume.restrict (Ioc a t), ∀ᵐ ω ∂Q, r ≠ τ ω := by
  have hMeas : MeasurableSet {p : Ω × ℝ | p.2 ≠ τ p.1} :=
    (measurableSet_eq_fun measurable_snd (hτ.comp measurable_fst)).compl
  apply (Measure.ae_ae_comm (μ := Q) (ν := volume.restrict (Ioc a t))
    (p := fun ω r => r ≠ τ ω) hMeas).1
  exact ae_of_all _ fun ω => ae_restrict_of_ae (by rw [ae_iff]; simp)

/-- The original selected expectation of a time-integrated stopped
test is controlled by the normalized tilted test. This keeps the
start mass random and only uses its common upper bound. -/
theorem integrated_selected_stopped_over_mass_le
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : Filtration ℝ mΩ) {a t C : ℝ} (hC : 0 ≤ C)
    {Z M A : ℝ → Ω → ℝ} {d : Ω → ℝ}
    (hZ : ∀ r ∈ Ioc a t, Measurable[F r] (Z r))
    (hM : ∀ r ∈ Ioc a t, Measurable[F r] (M r))
    (hA : ∀ r ∈ Ioc a t, Measurable (A r))
    (hA₀ : ∀ r ∈ Ioc a t, 0 ≤ᵐ[P] A r)
    (hTrim : ∀ r ∈ Ioc a t,
      Q.trim (F.le r) = (likelihoodMeasure P (A r)).trim (F.le r))
    (hZ₀ : ∀ r ∈ Ioc a t, 0 ≤ᵐ[P] Z r)
    (hId : ∀ r ∈ Ioc a t, ∀ᵐ ω ∂P,
      A r ω = d ω * M r ω ∧ (Z r ω ≠ 0 → 0 < M r ω ∧ 1 ≤ C * d ω))
    (hZProd : Integrable (fun z : Ω × ℝ => Z z.2 z.1) (P.prod (volume.restrict (Ioc a t))))
    (hdZProd : Integrable (fun z : Ω × ℝ => d z.1 * Z z.2 z.1) (P.prod (volume.restrict (Ioc a t))))
    (hQProd : Integrable (fun z : Ω × ℝ => Z z.2 z.1 / M z.2 z.1)
      (Q.prod (volume.restrict (Ioc a t)))) :
    (∫ ω, (∫ r in Ioc a t, Z r ω) ∂P) ≤
      C * ∫ ω, (∫ r in Ioc a t, Z r ω / M r ω) ∂Q := by
  let ν := volume.restrict (Ioc a t)
  let z (p : Ω × ℝ) := Z p.2 p.1
  let g (p : Ω × ℝ) := Z p.2 p.1 / M p.2 p.1
  change (∫ ω, ∫ r, z (ω,r) ∂ν ∂P) ≤ C * ∫ ω, ∫ r, g (ω,r) ∂ν ∂Q
  rw [← integral_prod _ hZProd, ← integral_prod _ hQProd,
    integral_prod_symm _ hZProd, integral_prod_symm _ hQProd, ← integral_const_mul]
  apply integral_mono_ae hZProd.swap.integral_prod_left (hQProd.swap.integral_prod_left.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hZProd.swap.prod_right_ae,
    hdZProd.swap.prod_right_ae] with r hr hiz hidz
  exact (integral_selected_stopped_over_mass (F.le r) (hZ r hr) (hM r hr) (hA r hr)
    (hA₀ r hr) (hTrim r hr) hidz hiz hC (hId r hr) (hZ₀ r hr)).2

/-- The time integral of the normalized annular generator bound
in absolute time. The slice domination need only hold almost everywhere. -/
theorem integral_interior_generator_le
    {a t m b q c C L : ℝ} (hm : 0 < m) (hat : a ≤ t) (hc : 0 < c)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hbq : 0 < b - q)
    {G : ℝ → ℝ} (hG : IntegrableOn G (Ioc a t))
    (hGb : ∀ᵐ r ∂volume.restrict (Ioc a t), G r ≤
      ((C * L) / c) * (m + (r - a)) ^ (b - q - 1)) :
    (∫ r in Ioc a t, G r) ≤ C * L / (c * (b - q)) * (m + (t - a)) ^ (b - q) := by
  let p := b - q - 1
  have hp : -1 < p := by dsimp [p]; linarith
  have hCont : ContinuousOn (fun r : ℝ => (m + (r - a)) ^ p) (Icc a t) := by
    intro r hr
    have hpos : 0 < m + (r - a) := add_pos_of_pos_of_nonneg hm (sub_nonneg.mpr hr.1)
    have hTime : Continuous (fun s : ℝ => m + (s - a)) := by fun_prop
    have hpCont : ContinuousAt (fun v : ℝ => v ^ p) (m + (r - a)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')
    exact (hpCont.comp (f := fun s : ℝ => m + (s - a)) (x := r) hTime.continuousAt).continuousWithinAt
  have hI : IntegrableOn (fun r : ℝ => (m + (r - a)) ^ p) (Ioc a t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1
      ((uIcc_of_le hat).symm ▸ hCont).intervalIntegrable
  have hShift :=
    frozen_shift_test_primitive (a := a) (sub_nonneg.mpr hat) (fun r => (m + (r - a)) ^ p)
  have he : (∫ r in Ioc 0 (t - a), (m + r) ^ p) = ∫ r in Ioc a t, (m + (r - a)) ^ p := by
    simpa only [add_sub_cancel_left, intervalIntegral.integral_of_le hat, add_sub_cancel] using hShift
  calc
    _ ≤ ∫ r in Ioc a t, (C * L / c) * (m + (r - a)) ^ p :=
      integral_mono_ae hG (hI.const_mul _) hGb
    _ = (C * L / c) * ∫ r in Ioc 0 (t - a), (m + r) ^ p := by rw [integral_const_mul, he]
    _ ≤ (C * L / c) * ((m + (t - a)) ^ (p + 1) / (p + 1)) :=
      mul_le_mul_of_nonneg_left (SelectionAnnularMass.integral_shifted_power_le hm (sub_nonneg.mpr hat) hp)
        (by positivity)
    _ = _ := by
      rw [show p + 1 = b - q by dsimp [p]; ring]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end SBM
