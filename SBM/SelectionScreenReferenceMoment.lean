import SBM.SelectionScreenInitialEnvelope
import SBM.SelectionMixedUpper

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SBM.SelectionScreenReferenceMoment

open SBM SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionScreenMoment
open SBM.SelectionScreenInitialEnvelope SBM.SelectionTerminalScreenPairing

private theorem radius_pos (k : ℕ) : 0 < dyadicRadius k :=
  Real.rpow_pos_of_pos (by norm_num) _

section
variable [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]

/-- The terminal signed-test inequality yields the actual weighted
screen moments. Choosing `usePrefix = false` gives a bound independent of
the scale. Choosing `usePrefix = true` gives growth linear in the depth
in the exponent. Both use the same moment constant and the same tilt. -/
theorem reference_screen_lintegral (Q : Measure WeightedProfile)
    {q ell C b tilt A ζ t x : ℝ} (hq : 0 < q) (hell : 0 ≤ ell)
    (hC : 0 ≤ C) (hb : 0 < b) (hA : 0 ≤ A) (hζ : 0 < ζ)
    (ht : 1 ≤ t) (ht₂ : t ≤ 2) (usePrefix : Bool) (k : ℕ)
    {f V H D Db : ℝ → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hf₀ : ∀ y, 0 ≤ f y)
    (hVi : Integrable (fun y => f y * V y)) (hV₀ : ∀ y, 0 ≤ V y)
    (hHm : Measurable H) (hH₀ : ∀ y, 0 ≤ H y)
    (hDm : Measurable D) (hDbm : Measurable Db)
    (hDb : ∀ y, 0 ≤ Db y ∧ Db y ≤ C * t ^ (-(1/2 : ℝ)) *
      min 1 ((q^2*t)^(-ell)) * Real.exp (-((1/3) * (y-x)^2/t)))
    (hH : ∀ y, H y ≤ A * screenWeight (dyadicRadius k) t (if usePrefix then 0 else ζ) x y)
    (hD : ∀ y, Db y ≤ D y ∧ D y ≤
      Real.exp (A * ∫ s in Ioc 0 t, (dyadicRadius k) ^ (if usePrefix then 0 else ζ) *
        (dyadicRadius k+s) ^ (-(1+(if usePrefix then 0 else ζ)))) * Db y)
    (hSigned :
      let G := if usePrefix then prefixTest b k x else gaussianTest b (dyadicRadius k) x
      (∫⁻ w, ENNReal.ofReal (baseDensity q ell w x *
        Real.exp (tilt * ∫ y, G y * fieldValue w y)) ∂Q) ≤ ENNReal.ofReal
          (q^(2*ell) * Real.exp (-(∫ y, f y * (V y-H y))) * (∫ y, f y * D y))) :
    let E := C * (∫ y, f y) * Real.exp (A*(∫ y, f y)+A/ζ)
    let L := A * Real.log 3
    let B (w : WeightedProfile) := if usePrefix then
      ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) w x
      else gaussianAverage b (dyadicRadius k) w x
    (∫⁻ w, ENNReal.ofReal (baseDensity q ell w x * Real.exp (tilt * B w)) ∂Q) ≤
      ENNReal.ofReal (E * Real.exp (if usePrefix then L*(k+1) else 0)) := by
  let a := dyadicRadius k
  let z := if usePrefix then (0 : ℝ) else ζ
  let F := ∫ y, f y
  let I := A * ∫ s in Ioc 0 t, a ^ z * (a+s)^(-(1+z))
  let B (w : WeightedProfile) := if usePrefix then
    ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) w x
    else gaussianAverage b a w x
  let R (w : WeightedProfile) := baseDensity q ell w x * Real.exp (tilt * B w)
  have hB : Measurable B := by
    cases usePrefix
    · exact ((continuous_gaussianAverage hb (radius_pos k)).comp
        (continuous_id.prodMk continuous_const)).measurable
    · exact Finset.measurable_fun_sum _ fun j _ => ((continuous_gaussianAverage hb (radius_pos j)).comp
        (continuous_id.prodMk continuous_const)).measurable
  have hRm : Measurable R :=
    (((continuous_baseDensity q ell).comp (continuous_id.prodMk continuous_const)).measurable).mul
      (hB.const_mul tilt).exp
  have hR₀ (w : WeightedProfile) : 0 ≤ R w :=
    mul_nonneg (baseDensity_bounds hq ell w x).1 (Real.exp_pos _).le
  have hS : (∫⁻ w, ENNReal.ofReal (R w) ∂Q) ≤ ENNReal.ofReal
      (q^(2*ell) * Real.exp (-(∫ y, f y * (V y-H y))) * (∫ y, f y * D y)) := by
    cases usePrefix
    · simpa only [R, B, a, Bool.false_eq_true, if_false, integral_gaussianTest_field] using hSigned
    · simpa only [R, B, Bool.true_eq, if_true, integral_prefixTest_field hb] using hSigned
  have hz : 0 ≤ z := by cases usePrefix <;> simp [z, hζ.le]
  obtain ⟨hDbi, hscale⟩ := SelectionMixedUpper.centered_terminal_pair_le (x := x) (c := 1/3)
    hq hell ht hC (by norm_num) hf hf₀ hDbm hDb
  obtain ⟨hRi, hmain⟩ := signed_screen_upper_of_pairings hRm.aestronglyMeasurable (ae_of_all _ hR₀)
    hf (ae_of_all _ hf₀) hHm.aestronglyMeasurable (ae_of_all _ hH₀) hVi (ae_of_all _ hV₀)
    hDbi (hfm.mul hDm).aestronglyMeasurable
    (radius_pos k) ht hz hA (Real.rpow_nonneg hq.le _) (y := id) (I := I)
    (ae_of_all _ hH) (ae_of_all _ fun y => ⟨(hDb y).1, (hD y).1, (hD y).2⟩) hscale hS
  change (∫⁻ w, ENNReal.ofReal (R w) ∂Q) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hRi (ae_of_all _ hR₀)]
  apply ENNReal.ofReal_le_ofReal
  have hF : 0 ≤ F := integral_nonneg hf₀
  have hI : A*F + I ≤ A*F + A/ζ + (if usePrefix then (A*Real.log 3)*((k : ℝ)+1) else 0) := by
    cases usePrefix
    · simpa only [Bool.false_eq_true, if_false, add_zero, I, z] using
        single_comparison_exponent (radius_pos k) (by linarith : 0 ≤ t) hζ hA
          (show A*F ≤ A*F from le_rfl) (show I ≤ I from le_rfl)
    · have h := prefix_comparison_exponent (by linarith : 0 ≤ t) ht₂ hA
        (show A*F ≤ A*F from le_rfl) k (show I ≤ _ from by
          simp only [I, z, if_true, Real.rpow_zero, one_mul, add_zero, Real.rpow_neg_one, a]
          exact le_rfl)
      simp only [if_true]
      linarith [div_nonneg hA hζ.le]
  refine hmain.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI) (mul_nonneg hC hF)).trans_eq ?_)
  rw [Real.exp_add, mul_assoc (C*F)]

end
end SBM.SelectionScreenReferenceMoment
