import SBM.RegularizedReplayComparison
import SBM.RegularizedWeakMartingale
import SBM.SelectionLaterResponseBounds

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The prescribed upper field has the exact same weak martingale
identity as the other regularized fields. -/
theorem PrescribedRegularizedMildOn.exists_testedWeakEquation
    {η T : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf) {b u : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hSrc : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < t then
        φ z.2.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2) else 0) ∧
      ∀ᵐ ω ∂P, (∫ x, φ x * u ω t x) =
        (∫ x, φ x * f x) + W.walshIntegral.integral N ω +
        (1 / 2) * (∫ s in 0..t, ∫ x, deriv (deriv φ) x * u ω s x) +
        ∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * b ω p.1 p.2 ∂intensity := by
  obtain ⟨_, hM, hU⟩ := U.moments
  exact W.exists_regularized_testedWeakEquation hη hf hfI hBf u b U.predictable hb hSrc
    hφ hφ₁ hφ₂ hΔ hB hD hE ht.1 hM (fun p hp => hU _ ⟨hp.1, hp.2.trans ht.2⟩ _)
    (fun s hs x => U.mild s ⟨hs.1, hs.2.trans ht.2⟩ x)

/-- The maximum source in the upper comparison is integrable when both
realized replay sources have compact spacetime support. -/
theorem RegularizedReplayState.integrable_max_source_of_support
    {η : ℝ} (hη : 0 ≤ η) {d : BoundedPredictableField F}
    (U V : RegularizedReplayState W η d) {T A : ℝ}
    (hU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → V.control ω r y = 0) :
    ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime =>
      max (regularizedDriftSource η U.control U.field ω p.1 p.2)
        (regularizedDriftSource η V.control V.field ω p.1 p.2)) intensity := by
  obtain ⟨_, hI⟩ := U.integrableSource_of_support hη hU
  obtain ⟨_, hJ⟩ := V.integrableSource_of_support hη hV
  filter_upwards [hI, hJ] with _ hI hJ
  exact hI.sup hJ

/-- The square-root bracket estimate extends to the regularization's
positive-part convention without an extra pointwise nonnegativity input. -/
private theorem regularizedCoeff_ordered_gap {η a b : ℝ} (hη : 0 ≤ η) (hab : a ≤ b) :
    (regularizedCoeff η b - regularizedCoeff η a) ^ 2 ≤ b - a := by
  have hMax := max_le_max_right (0 : ℝ) hab
  have he (z : ℝ) : regularizedCoeff η (max z 0) = regularizedCoeff η z := by
    unfold regularizedCoeff
    rw [max_eq_left (le_max_right z 0)]
  have h := regularizedCoeff_sq_sub_le hη (le_max_right b 0) (le_max_right a 0)
  rw [he, he, abs_of_nonneg (sub_nonneg.mpr hMax)] at h
  refine h.trans ?_
  rcases le_total b 0 with hb | hb
  · rw [max_eq_right hb, max_eq_right (hab.trans hb)]
    linarith
  · rw [max_eq_left hb]
    linarith [le_max_left a 0]

/-- The archive's four-field response comparison at one observation.
All four ordering facts can come from the common-noise source envelopes. -/
theorem later_response_envelope_bounds {η X Y Xt Yt Xh Yh : ℝ} (hη : 0 ≤ η)
    (hX : X ≤ Xh) (hXt : Xt ≤ Xh) (hY : Y ≤ Yh) (hYt : Yt ≤ Yh) :
    let D := (Xh - Xt) + (Yh - Y)
    let k := (regularizedCoeff η Xh - regularizedCoeff η Xt) +
      (regularizedCoeff η Yh - regularizedCoeff η Y)
    0 ≤ D ∧ X - Y - D ≤ Xt - Yt ∧ 0 ≤ k ∧ k ^ 2 ≤ 2 * D := by
  have hMono : Monotone (regularizedCoeff η) := fun _ _ h =>
    sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add_right (max_le_max_right 0 h) _)) _
  have h₁ := regularizedCoeff_ordered_gap hη hXt
  have h₂ := regularizedCoeff_ordered_gap hη hY
  dsimp only
  refine ⟨by linarith, by linarith, add_nonneg (sub_nonneg.mpr (hMono hXt))
    (sub_nonneg.mpr (hMono hY)), ?_⟩
  nlinarith [sq_nonneg ((regularizedCoeff η Xh - regularizedCoeff η Xt) -
    (regularizedCoeff η Yh - regularizedCoeff η Y))]

end SBM
