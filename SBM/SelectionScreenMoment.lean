import SBM.SelectionLaplaceMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped ENNReal Interval

namespace SBM.SelectionScreenMoment

open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionLaplaceMoments SBM.SelectionProposalFrequency

/-- The prefix comparison factor integrates the reciprocal of the
shifted time. This is the pathwise Feynman–Kac exponent envelope. -/
theorem prefix_heat_envelope_integral {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ s in Ioc 0 t, (a + s)⁻¹) = Real.log (1 + t / a) := by
  rw [← intervalIntegral.integral_of_le ht]
  have h := intervalIntegral.integral_comp_add_left (fun s : ℝ => s⁻¹) a (a := 0) (b := t)
  rw [h, add_zero]
  have hn : (0 : ℝ) ∉ [[a, a + t]] := by
    rw [uIcc_of_le (by linarith : a ≤ a + t)]
    intro h
    exact ha.not_ge h.1
  rw [integral_inv hn]
  congr 1
  field_simp

/-- Dyadic depth controls the logarithmic comparison uniformly over
the observation window. -/
theorem dyadic_log_envelope {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) (k : ℕ) :
    Real.log (1 + t / dyadicRadius k) ≤ Real.log 3 * ((k : ℝ) + 1) := by
  have hk : 0 < dyadicRadius k := by unfold dyadicRadius; positivity
  have hf : 1 + t / dyadicRadius k ≤ (3 : ℝ) ^ (k + 1) := by
    unfold dyadicRadius
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, Real.rpow_natCast, pow_succ]
    have hone : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hpow : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have ht₂ := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (2 : ℝ) ^ k by positivity)
    have h3 := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (3 : ℝ) by norm_num)
    linarith only [hone, ht₂, h3]
  have hh : 0 < 1 + t / dyadicRadius k := by positivity
  refine (Real.log_le_log hh hf).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

/-- The single-scale screen uses stronger spatial weight decay,
whose time integral is uniformly bounded by the reciprocal of the
extra exponent. -/
theorem single_heat_envelope_integral {a t ζ : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hζ : 0 < ζ) :
    (∫ s in Ioc 0 t, a ^ ζ * (a + s) ^ (-(1 + ζ))) ≤ 1 / ζ := by
  have hp : -(1 + ζ) < -1 := by linarith
  have hI := integrableOn_Ioi_rpow_of_lt hp ha
  have h := setIntegral_mono_set (s := Ioc a (a + t)) (t := Ioi a)
    (hI.const_mul (a ^ ζ))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => mul_nonneg
      (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (ha.trans hs).le _))
    (show Ioc a (a + t) ⊆ Ioi a from fun _ p => p.1).eventuallyLE
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + t)] at h
  rw [← intervalIntegral.integral_of_le ht]
  have hs := intervalIntegral.integral_comp_add_left
    (fun s : ℝ => a ^ ζ * s ^ (-(1 + ζ))) a (a := 0) (b := t)
  rw [hs, add_zero]
  refine h.trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hp ha, show -(1 + ζ) + 1 = -ζ by ring,
    Real.rpow_neg ha.le]
  field_simp [(Real.rpow_pos_of_pos ha ζ).ne', hζ.ne']

/-- The exact signed transform and its strength derivative give the
screen moment upper bound by the archived comparison. U₀ is the
unperturbed logarithmic transform, fH is the terminal perturbation
pairing, and I is its time-integrated comparison envelope. -/
theorem signed_screen_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X W : Ω → ℝ} (hX : Measurable X) (hW : Measurable W)
    (hX₀ : ∀ᵐ p ∂μ, 0 ≤ X p) {q₀ q v₀ D Db U₀ fH I C : ℝ} (hq : q₀ < q)
    {V : ℝ → ℝ} {ell : ℝ} (hq' : 0 < q)
    (hbase : (∫ p, Real.exp (W p - q₀ * X p) ∂μ) = Real.exp (-v₀))
    (hLap : ∀ r ≥ 0, (∫ p, Real.exp (W p - (q + r) * X p) ∂μ) =
      Real.exp (-V r))
    (hD : HasDerivWithinAt V D (Ici 0) 0)
    (hV : V 0 = U₀ - fH) (hU : 0 ≤ U₀) (hDb : 0 ≤ Db)
    (hcomp : D ≤ Real.exp I * Db) (hscale : q ^ (2 * ell) * Db ≤ C) :
    Integrable (fun p => q ^ (2 * ell) * (X p * Real.exp (W p - q * X p))) μ ∧
      (∫ p, q ^ (2 * ell) * (X p * Real.exp (W p - q * X p)) ∂μ) ≤ C * Real.exp (fH + I) := by
  obtain ⟨hi, hEq⟩ := signed_laplace_screen_moment hX hW hX₀ hq hbase hLap hD
  let a := q ^ (2 * ell)
  have ha : 0 ≤ a := Real.rpow_nonneg hq'.le _
  refine ⟨hi.const_mul a, ?_⟩
  change (∫ p, a * _ ∂μ) ≤ _
  rw [integral_const_mul, hEq, hV]
  calc
    _ ≤ a * (Real.exp fH * (Real.exp I * Db)) := by
      apply mul_le_mul_of_nonneg_left _ ha
      exact (mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
          (mul_nonneg (Real.exp_pos _).le hDb))
    _ = (a * Db) * Real.exp (fH + I) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le

/-- Convert the prefix path envelope into the exponent required
by the finite-screen theorem. -/
theorem prefix_comparison_exponent {t A F I fH : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hA : 0 ≤ A) (hf : fH ≤ F) (k : ℕ)
    (hI : I ≤ A * ∫ s in Ioc 0 t, (dyadicRadius k + s)⁻¹) :
    fH + I ≤ F + (A * Real.log 3) * ((k : ℝ) + 1) := by
  have hk : 0 < dyadicRadius k := by unfold dyadicRadius; positivity
  rw [prefix_heat_envelope_integral hk ht] at hI
  exact (add_le_add hf (hI.trans (mul_le_mul_of_nonneg_left (dyadic_log_envelope ht ht' k) hA))).trans_eq (by ring)

/-- The single-scale path envelope gives a depth-independent
exponent for the terminal screen. -/
theorem single_comparison_exponent {t a ζ A F I fH : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hζ : 0 < ζ) (hA : 0 ≤ A) (hf : fH ≤ F)
    (hI : I ≤ A * ∫ s in Ioc 0 t, a ^ ζ * (a + s) ^ (-(1 + ζ))) :
    fH + I ≤ F + A / ζ := by
  exact (add_le_add hf (hI.trans (mul_le_mul_of_nonneg_left (single_heat_envelope_integral ha ht hζ) hA))).trans_eq (by ring)

/-- Fubini converts a uniform pointwise screen estimate into the
weighted screen estimate expected by proposal selection. The
spatial window has length two. -/
theorem proposalTilt_screen_upper
    [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]
    {Q : Measure WeightedProfile} [IsFiniteMeasure Q] {q ell B : ℝ}
    (hq : 0 < q) {W : WeightedProfile × ℝ → ℝ} (hW : Measurable W)
    (hwi : ∀ x ∈ Icc (-1 : ℝ) 1,
      Integrable (fun w => baseDensity q ell w x * Real.exp (W (w, x))) Q)
    (hw : ∀ x ∈ Icc (-1 : ℝ) 1,
      (∫ w, baseDensity q ell w x * Real.exp (W (w, x)) ∂Q) ≤ B) :
    Integrable (fun p => Real.exp (W p)) (proposalTilt Q q ell) ∧
      (∫ p, Real.exp (W p) ∂proposalTilt Q q ell) ≤ 2 * B := by
  let ν := (volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)
  let f := fun p : WeightedProfile × ℝ => baseDensity q ell p.1 p.2 * Real.exp (W p)
  have hL := (continuous_baseDensity q ell).measurable
  have hfm : Measurable f := hL.mul (Real.continuous_exp.measurable.comp hW)
  have hf₀ (p : WeightedProfile × ℝ) : 0 ≤ f p :=
    mul_nonneg (baseDensity_bounds hq ell _ _).1 (Real.exp_pos _).le
  have hbound : ∀ᵐ x ∂ν, ‖∫ w, f (w, x) ∂Q‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun w => hf₀ (w, x))]
    exact hw x hx
  have hconvert : (fun x => ∫ w, ‖f (w, x)‖ ∂Q) = fun x => ∫ w, f (w, x) ∂Q := by
    ext x
    exact integral_congr_ae (ae_of_all _ fun w => Real.norm_of_nonneg (hf₀ (w, x)))
  have hi : Integrable f (Q.prod ν) := by
    refine (integrable_prod_iff' hfm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (ae_restrict_mem measurableSet_Icc).mono hwi
    · rw [hconvert]
      exact (integrable_const B).mono' (hfm.stronglyMeasurable.integral_prod_left' (μ := Q)).aestronglyMeasurable
        hbound
  have hconv : (fun p : WeightedProfile × ℝ =>
      (ENNReal.ofReal (baseDensity q ell p.1 p.2)).toReal • Real.exp (W p)) = f := by
    ext p
    rw [ENNReal.toReal_ofReal (baseDensity_bounds hq ell _ _).1, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [proposalTilt, integrable_withDensity_iff_integrable_smul₀'
      hL.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hconv]
    exact hi
  rw [proposalTilt, integral_withDensity_eq_integral_toReal_smul₀ hL.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hconv, integral_prod_symm _ hi]
  calc
    _ ≤ ∫ _x, B ∂ν := integral_mono_ae hi.integral_prod_right (integrable_const _)
      ((ae_restrict_mem measurableSet_Icc).mono hw)
    _ = _ := by
      dsimp only [ν]
      rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num

end SBM.SelectionScreenMoment
