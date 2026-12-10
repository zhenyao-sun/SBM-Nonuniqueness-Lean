import SBM.SelectionScreenMoment

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM.SelectionTerminalScreenPairing

open SBM.SelectionPacking SBM.SelectionScreenMoment

/-- The spatial envelopes for the prefix and the single-scale screens
have a common formula. The prefix corresponds to extra exponent zero. -/
noncomputable def screenWeight (a s ζ x y : ℝ) : ℝ :=
  a ^ ζ * (a + s + (y - x) ^ 2) ^ (-(1 + ζ))

/-- Taking the spatial supremum drops the squared distance. -/
theorem screenWeight_le_time {a s ζ x y : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hζ : 0 ≤ ζ) :
    screenWeight a s ζ x y ≤ a ^ ζ * (a + s) ^ (-(1 + ζ)) := by
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) (le_add_of_nonneg_right (sq_nonneg _))
      (by linarith)) (Real.rpow_nonneg ha.le _)

/-- At the terminal observation time both spatial envelopes are at
most one. For the single-scale envelope use the ratio a/(a+t). -/
theorem screenWeight_terminal_le_one {a t ζ x y : ℝ}
    (ha : 0 < a) (ht : 1 ≤ t) (hζ : 0 ≤ ζ) :
    screenWeight a t ζ x y ≤ 1 := by
  have ht₀ : 0 ≤ t := by linarith
  have hd : 0 < a + t := add_pos_of_pos_of_nonneg ha ht₀
  have hda : a ≤ a + t := le_add_of_nonneg_right ht₀
  have hd₁ : 1 ≤ a + t := by linarith
  refine (screenWeight_le_time ha ht₀ hζ).trans ?_
  rw [Real.rpow_neg hd.le, Real.rpow_add hd, Real.rpow_one]
  have hratio : 0 ≤ a ^ ζ / (a + t) ^ ζ := by positivity
  have hratio₁ : a ^ ζ / (a + t) ^ ζ ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hd _)).2 (Real.rpow_le_rpow ha.le hda hζ)
  calc
    _ = (a ^ ζ / (a + t) ^ ζ) * (a + t)⁻¹ := by rw [mul_inv_rev]; ring
    _ ≤ 1 * 1 := mul_le_mul hratio₁ (inv_le_one_of_one_le₀ hd₁) (by positivity) zero_le_one
    _ = _ := one_mul _

/-- Terminal perturbation pairing for either archived heat envelope.
The constant is the perturbation prefactor times the initial mass. -/
theorem terminal_pairing_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f H y : Y → ℝ} (hf : Integrable f ν) (hf₀ : ∀ᵐ p ∂ν, 0 ≤ f p)
    (hH : AEStronglyMeasurable H ν) (hH₀ : ∀ᵐ p ∂ν, 0 ≤ H p)
    {a t ζ x A : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hA : 0 ≤ A)
    (hbound : ∀ᵐ p ∂ν, H p ≤ A * screenWeight a t ζ x (y p)) :
    Integrable (fun p => f p * H p) ν ∧
      (∫ p, f p * H p ∂ν) ≤ A * ∫ p, f p ∂ν := by
  have hdom : ∀ᵐ p ∂ν, 0 ≤ f p * H p ∧ f p * H p ≤ A * f p := by
    filter_upwards [hf₀, hH₀, hbound] with p hfp hHp hb
    refine ⟨mul_nonneg hfp hHp, ?_⟩
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_of_le_one_right hA (screenWeight_terminal_le_one ha ht hζ))) hfp
  have hi := (hf.const_mul A).mono' (hf.aestronglyMeasurable.mul hH)
    (hdom.mono fun p hp => (Real.norm_of_nonneg hp.1).trans_le hp.2)
  exact ⟨hi, (integral_mono_ae hi (hf.const_mul A) (hdom.mono fun _ hp => hp.2)).trans_eq
    (integral_const_mul _ _)⟩

/-- An integrated perturbation along an arbitrary measurable heat
path is controlled by the spatially uniform time envelope. -/
theorem path_integral_le_time {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {a t ζ x A : ℝ} (ha : 0 < a) (hζ : 0 ≤ ζ) (hA : 0 ≤ A)
    {H : ℝ → ℝ → ℝ} {path : P → ℝ → ℝ}
    (hm : ∀ᵐ p ∂μ, AEStronglyMeasurable (fun s => H s (path p s)) (volume.restrict (Ioc 0 t)))
    (hH₀ : ∀ s z, 0 ≤ H s z)
    (hH : ∀ s ∈ Ioc 0 t, ∀ z, H s z ≤ A * screenWeight a s ζ x z)
    (hEnv : IntegrableOn (fun s => a ^ ζ * (a + s) ^ (-(1 + ζ))) (Ioc 0 t)) :
    ∀ᵐ p ∂μ, IntegrableOn (fun s => H s (path p s)) (Ioc 0 t) ∧
      0 ≤ ∫ s in Ioc 0 t, H s (path p s) ∧
      (∫ s in Ioc 0 t, H s (path p s)) ≤ A * ∫ s in Ioc 0 t, a ^ ζ * (a + s) ^ (-(1 + ζ)) := by
  filter_upwards [hm] with p hpm
  have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 t), H s (path p s) ≤
      A * (a ^ ζ * (a + s) ^ (-(1 + ζ))) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      (hH s hs _).trans (mul_le_mul_of_nonneg_left (screenWeight_le_time ha hs.1.le hζ) hA)
  have hi : IntegrableOn (fun s => H s (path p s)) (Ioc 0 t) :=
    (hEnv.const_mul A).mono' hpm (hb.mono fun s h =>
      (Real.norm_of_nonneg (hH₀ s (path p s))).trans_le h)
  exact ⟨hi, integral_nonneg fun s => hH₀ s (path p s),
    (integral_mono_ae hi (hEnv.const_mul A) hb).trans_eq (integral_const_mul _ _)⟩

/-- Comparison of the two Feynman–Kac path weights once the reference
path integral is known. No construction of the path law is needed. -/
theorem feynmanKac_weight_comparison {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {B G : P → ℝ} (hB : Integrable B μ) (hB₀ : ∀ᵐ p ∂μ, 0 ≤ B p)
    (hG : AEStronglyMeasurable G μ) {I : ℝ} (hb : ∀ᵐ p ∂μ, 0 ≤ G p ∧ G p ≤ I) :
    Integrable (fun p => B p * Real.exp (G p)) μ ∧
      (∫ p, B p ∂μ) ≤ (∫ p, B p * Real.exp (G p) ∂μ) ∧
      (∫ p, B p * Real.exp (G p) ∂μ) ≤ Real.exp I * ∫ p, B p ∂μ := by
  have hu : ∀ᵐ p ∂μ, B p * Real.exp (G p) ≤ Real.exp I * B p := by
    filter_upwards [hB₀, hb] with p hp hg
    rw [mul_comm (Real.exp I)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg.2) hp
  have hi := (hB.const_mul (Real.exp I)).mono'
    (hB.aestronglyMeasurable.mul (Real.continuous_exp.comp_aestronglyMeasurable hG)) (by
      filter_upwards [hB₀, hu] with p hp h
      change ‖B p * Real.exp (G p)‖ ≤ _
      rwa [Real.norm_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)])
  have hl : ∀ᵐ p ∂μ, B p ≤ B p * Real.exp (G p) := by
    filter_upwards [hB₀, hb] with p hp hg
    exact le_mul_of_one_le_right hp (Real.one_le_exp hg.1)
  exact ⟨hi, integral_mono_ae hB hi hl,
    (integral_mono_ae hi (hB.const_mul _) hu).trans_eq (integral_const_mul _ _)⟩

/-- Transfer a Feynman–Kac density comparison to the terminal pairing.
This is the reference strength pairing that appears after signed
insertion, with the same deterministic factor for each terminal point. -/
theorem terminal_strength_pairing {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f D Db : Y → ℝ} (hDb : Integrable (fun y => f y * Db y) ν)
    (hf : ∀ᵐ y ∂ν, 0 ≤ f y) (hD : AEStronglyMeasurable (fun y => f y * D y) ν)
    {I : ℝ} (hcomp : ∀ᵐ y ∂ν, 0 ≤ Db y ∧ Db y ≤ D y ∧ D y ≤ Real.exp I * Db y) :
    Integrable (fun y => f y * D y) ν ∧
      0 ≤ (∫ y, f y * Db y ∂ν) ∧
      (∫ y, f y * Db y ∂ν) ≤ (∫ y, f y * D y ∂ν) ∧
      (∫ y, f y * D y ∂ν) ≤ Real.exp I * ∫ y, f y * Db y ∂ν := by
  have hu : ∀ᵐ y ∂ν, 0 ≤ f y * D y ∧ f y * D y ≤ Real.exp I * (f y * Db y) := by
    filter_upwards [hf, hcomp] with y hy ⟨h₀, hl, hr⟩
    exact ⟨mul_nonneg hy (h₀.trans hl), (mul_le_mul_of_nonneg_left hr hy).trans_eq (by ring)⟩
  have hi := (hDb.const_mul (Real.exp I)).mono' hD (hu.mono fun _ hp =>
    (Real.norm_of_nonneg hp.1).trans_le hp.2)
  have hL := (hf.and hcomp).mono fun _ hp => mul_le_mul_of_nonneg_left hp.2.2.1 hp.1
  exact ⟨hi, integral_nonneg_of_ae ((hf.and hcomp).mono fun _ hp => mul_nonneg hp.1 hp.2.1),
    integral_mono_ae hDb hi hL,
    (integral_mono_ae hi (hDb.const_mul _) (hu.mono fun _ hp => hp.2)).trans_eq (integral_const_mul _ _)⟩

/-- The shifted time envelope is locally integrable on the entire
observation window, including its initial endpoint. -/
theorem time_weight_integrable {a t ζ : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s => a ^ ζ * (a + s) ^ (-(1 + ζ))) (Ioc 0 t) := by
  by_cases ht : 0 ≤ t
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact ((Real.continuousAt_rpow_const (a + s) _ (Or.inl (by linarith [hs.1]))).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt.const_mul _
  · have he : Ioc 0 t = ∅ := Ioc_eq_empty (not_lt_of_ge (le_of_not_ge ht))
    rw [he]
    exact integrableOn_empty

/-- The integrated path envelope yields the reference-to-perturbed
strength comparison at the spatial point of the kernel formula.
The two equalities are the actual Feynman–Kac representations. -/
theorem strength_comparison_of_paths {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {a t ζ x A : ℝ} (ha : 0 < a) (hζ : 0 ≤ ζ) (hA : 0 ≤ A)
    {H : ℝ → ℝ → ℝ} {path : P → ℝ → ℝ} {B : P → ℝ}
    (hB : Integrable B μ) (hB₀ : ∀ᵐ p ∂μ, 0 ≤ B p)
    (hm : ∀ᵐ p ∂μ, AEStronglyMeasurable (fun s => H s (path p s)) (volume.restrict (Ioc 0 t)))
    (hG : AEStronglyMeasurable (fun p => ∫ s in Ioc 0 t, H s (path p s)) μ)
    (hH₀ : ∀ s z, 0 ≤ H s z)
    (hH : ∀ s ∈ Ioc 0 t, ∀ z, H s z ≤ A * screenWeight a s ζ x z)
    {Db D : ℝ} (hRef : Db = ∫ p, B p ∂μ)
    (hPert : D = ∫ p, B p * Real.exp (∫ s in Ioc 0 t, H s (path p s)) ∂μ) :
    0 ≤ Db ∧ Db ≤ D ∧
      D ≤ Real.exp (A * ∫ s in Ioc 0 t, a ^ ζ * (a + s) ^ (-(1 + ζ))) * Db := by
  have hg := path_integral_le_time ha hζ hA hm hH₀ hH (time_weight_integrable ha)
  obtain ⟨_, hl, hu⟩ := feynmanKac_weight_comparison hB hB₀ hG (hg.mono fun _ hp => hp.2)
  rw [hRef, hPert]
  exact ⟨integral_nonneg_of_ae hB₀, hl, hu⟩

/-- The Feynman–Kac formulas can be used with different path laws
at different terminal points. Only the time envelope must be
uniform to pass the comparison through the initial pairing. -/
theorem terminal_strength_of_feynmanKac {Y P : Type*}
    [MeasurableSpace Y] [MeasurableSpace P] {ν : Measure Y}
    {a t ζ x A : ℝ} (ha : 0 < a) (hζ : 0 ≤ ζ) (hA : 0 ≤ A)
    {H : ℝ → ℝ → ℝ} (hH₀ : ∀ s z, 0 ≤ H s z)
    (hH : ∀ s ∈ Ioc 0 t, ∀ z, H s z ≤ A * screenWeight a s ζ x z)
    (μ : Y → Measure P) (path : Y → P → ℝ → ℝ) (B : Y → P → ℝ)
    {f Db D : Y → ℝ}
    (hf : ∀ᵐ y ∂ν, 0 ≤ f y) (hDb : Integrable (fun y => f y * Db y) ν)
    (hD : AEStronglyMeasurable (fun y => f y * D y) ν)
    (hPaths : ∀ᵐ y ∂ν, Integrable (B y) (μ y) ∧ (∀ᵐ p ∂μ y, 0 ≤ B y p) ∧
      (∀ᵐ p ∂μ y, AEStronglyMeasurable (fun s => H s (path y p s)) (volume.restrict (Ioc 0 t))) ∧
      AEStronglyMeasurable (fun p => ∫ s in Ioc 0 t, H s (path y p s)) (μ y) ∧
      Db y = (∫ p, B y p ∂μ y) ∧
      D y = (∫ p, B y p * Real.exp (∫ s in Ioc 0 t, H s (path y p s)) ∂μ y)) :
    Integrable (fun y => f y * D y) ν ∧
      0 ≤ (∫ y, f y * Db y ∂ν) ∧
      (∫ y, f y * Db y ∂ν) ≤ (∫ y, f y * D y ∂ν) ∧
      (∫ y, f y * D y ∂ν) ≤
        Real.exp (A * ∫ s in Ioc 0 t, a ^ ζ * (a + s) ^ (-(1 + ζ))) *
          ∫ y, f y * Db y ∂ν := by
  refine terminal_strength_pairing hDb hf hD (hPaths.mono fun y hy => ?_)
  obtain ⟨hi, hb, hm, hg, hr, hp⟩ := hy
  exact strength_comparison_of_paths ha hζ hA hi hb hm hg hH₀ hH hr hp

/-- The archived signed test gives an inequality for a nonnegative
expectation by Fatou. The extended-real form also yields
integrability. Use the terminal pairings to bound the right-hand
side, without requiring a signed Laplace equality. -/
theorem signed_screen_upper_of_pairings {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Y} {R : Ω → ℝ} (hR : AEStronglyMeasurable R μ)
    (hR₀ : ∀ᵐ p ∂μ, 0 ≤ R p) {f H Vb D Db y : Y → ℝ}
    (hf : Integrable f ν) (hf₀ : ∀ᵐ z ∂ν, 0 ≤ f z)
    (hH : AEStronglyMeasurable H ν) (hH₀ : ∀ᵐ z ∂ν, 0 ≤ H z)
    (hVb : Integrable (fun z => f z * Vb z) ν) (hVb₀ : ∀ᵐ z ∂ν, 0 ≤ Vb z)
    (hDb : Integrable (fun z => f z * Db z) ν)
    (hD : AEStronglyMeasurable (fun z => f z * D z) ν)
    {a t ζ x A I S C : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (hζ : 0 ≤ ζ)
    (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hbound : ∀ᵐ z ∂ν, H z ≤ A * screenWeight a t ζ x (y z))
    (hcomp : ∀ᵐ z ∂ν, 0 ≤ Db z ∧ Db z ≤ D z ∧ D z ≤ Real.exp I * Db z)
    (hscale : S * (∫ z, f z * Db z ∂ν) ≤ C)
    (hsigned : (∫⁻ p, ENNReal.ofReal (R p) ∂μ) ≤ ENNReal.ofReal
      (S * Real.exp (-(∫ z, f z * (Vb z - H z) ∂ν)) * (∫ z, f z * D z ∂ν))) :
    Integrable R μ ∧ (∫ p, R p ∂μ) ≤ C * Real.exp (A * (∫ z, f z ∂ν) + I) := by
  obtain ⟨hHi, hHbd⟩ := terminal_pairing_le hf hf₀ hH hH₀ ha ht hζ hA hbound
  obtain ⟨_, hbase₀, hlow, hup⟩ := terminal_strength_pairing hDb hf₀ hD hcomp
  have hnonneg := integral_nonneg_of_ae ((hf₀.and hVb₀).mono fun _ h => mul_nonneg h.1 h.2)
  have hv : (∫ z, f z * (Vb z - H z) ∂ν) = (∫ z, f z * Vb z ∂ν) - ∫ z, f z * H z ∂ν := by
    simp only [mul_sub, integral_sub hVb hHi]
  have hpos : 0 ≤ S * Real.exp (-(∫ z, f z * (Vb z - H z) ∂ν)) *
      (∫ z, f z * D z ∂ν) := by
    exact mul_nonneg (mul_nonneg hS (Real.exp_pos _).le) (hbase₀.trans hlow)
  have hRi : Integrable R μ :=
    ⟨hR, (hasFiniteIntegral_iff_ofReal hR₀).2 (hsigned.trans_lt ENNReal.ofReal_lt_top)⟩
  have hmain : (∫ p, R p ∂μ) ≤ S * Real.exp (-(∫ z, f z * (Vb z - H z) ∂ν)) *
      (∫ z, f z * D z ∂ν) := by
    rw [integral_eq_lintegral_of_nonneg_ae hR₀ hR]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsigned).trans_eq (ENNReal.toReal_ofReal hpos)
  refine ⟨hRi, hmain.trans ?_⟩
  rw [hv]
  have hexp := Real.exp_le_exp.mpr (show -((∫ z, f z * Vb z ∂ν) - ∫ z, f z * H z ∂ν) ≤
    A * (∫ z, f z ∂ν) by linarith only [hnonneg, hHbd])
  calc
    _ ≤ (S * Real.exp (A * ∫ z, f z ∂ν)) * (Real.exp I * ∫ z, f z * Db z ∂ν) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp hS) hup (hbase₀.trans hlow)
        (mul_nonneg hS (Real.exp_pos _).le)
    _ = (S * ∫ z, f z * Db z ∂ν) * Real.exp (A * (∫ z, f z ∂ν) + I) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le

end SBM.SelectionTerminalScreenPairing
