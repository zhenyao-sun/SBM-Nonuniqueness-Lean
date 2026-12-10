import SBM.TiltCoordinateUniqueness
import SBM.PredictableContinuousControl
import SBM.RegularizedControlledGlobal
import SBM.WhiteNoiseSpatialBrownian

open MeasureTheory ProbabilityTheory Set

namespace SBM

/-- The coordinate feedback supplies a spatially weighted multiplier on
the chosen time interval. -/
noncomputable def clippedTiltControl {Ω : Type} (s T a : ℝ)
    (C : ℝ → Ω → ℝ) (w : ℝ → ℝ) : Field Ω :=
  fun ω t y => if t ∈ Ioc s T then clippedTiltDrift a (C t ω) * w y else 0

theorem abs_clippedTiltControl_le {Ω : Type} {s T a R : ℝ}
    (C : ℝ → Ω → ℝ) {w : ℝ → ℝ} (hR : 0 ≤ R) (hw : ∀ y, |w y| ≤ R) :
    ∀ ω t x, |clippedTiltControl s T a C w ω t x| ≤ (2 * |a|) * R := by
  intro ω t x
  by_cases h : t ∈ Ioc s T
  · rw [clippedTiltControl, if_pos h, abs_mul]
    exact mul_le_mul (abs_clippedTiltDrift_le a (C t ω)) (hw x) (abs_nonneg _) (by positivity)
  · rw [clippedTiltControl, if_neg h, abs_zero]
    positivity

theorem integral_weight_mul_clippedTiltControl {Ω : Type} {s T a t : ℝ}
    (ht : t ∈ Ioc s T) (C : ℝ → Ω → ℝ) (ω : Ω) {w : ℝ → ℝ}
    (hunit : (∫ y, w y ^ 2) = 1) :
    (∫ y, w y * clippedTiltControl s T a C w ω t y) = clippedTiltDrift a (C t ω) := by
  have hpoint (y : ℝ) : w y * clippedTiltControl s T a C w ω t y =
      clippedTiltDrift a (C t ω) * w y ^ 2 := by
    rw [clippedTiltControl, if_pos ht]
    ring
  simp_rw [hpoint, integral_const_mul, hunit, mul_one]

/-- The continuous coordinate and the regularized field with its clipped
feedback can be solved together using the same supplied white noise.
This construction is valid before introducing the random stop. -/
theorem WhiteNoise.exists_clipped_regularized_pair
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (a : ℝ)
    (d : BoundedPredictableField F) {w : ℝ → ℝ} (hw : Measurable w)
    (hL : MemLp w 2 volume) (hunit : (∫ y, w y ^ 2) = 1)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ y, |w y| ≤ R) :
    ∃ B C : ℝ → Ω → ℝ, ∃ u : Field Ω,
      (∀ t ≥ 0, Measurable[F.filtration t] (B t)) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧ B s =ᵐ[P] 0 ∧
      (∀ r (hr : r ∈ Icc s T), ∀ t ∈ Icc s T, ∀ hrt : r ≤ t,
        (B t - B r) =ᵐ[P] (W.walshIntegral.integral
          (PredictableL2.ofSpatialWeight (hs.trans hr.1) hrt hw hL) : Ω → ℝ) ∧
        HasLaw (B t - B r) (gaussianReal 0 (t - r).toNNReal) P ∧
        Indep ((borel ℝ).comap (B t - B r)) (F.filtration r) P) ∧
      (∀ ω, ContinuousOn (fun t => C t ω) (Icc s T)) ∧
      (∀ t ∈ Icc s T, Measurable[F.filtration t] (C t)) ∧
      (∀ ω t, t ∈ Icc s T → C t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C r ω)) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → u ω t x = d.val ω t x) ∧
      (∀ T' : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T' →
        Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂P, u ω t x = d.val ω t x + W.walshIntegral.integral g ω +
          driftConvolution (regularizedDriftSource η (clippedTiltControl s T a C w) u) ω t x := by
  obtain ⟨B, hBm, hBc, hB₀, hBinc⟩ := W.exists_spatialBrownian_with_walsh hs hsT hw hL hunit
  obtain ⟨C, hCc, hCm, hCe⟩ :=
    exists_adapted_clippedTiltCoordinate F.filtration hsT B (fun ω => (hBc ω).continuousOn)
      (fun t ht => hBm t (hs.trans ht.1)) a
  have hmeas : Measurable[F.predictable] (fun z : Ω × SpaceTime =>
      clippedTiltControl s T a C w z.1 z.2.1 z.2.2) :=
    F.predictable_continuousControl hs (fun t ω => clippedTiltDrift a (C t ω)) w
      (fun t ht => (lipschitz_clippedTiltDrift a).continuous.measurable.comp (hCm t ht))
      (fun ω => (lipschitz_clippedTiltDrift a).continuous.comp_continuousOn (hCc ω)) hw
  obtain ⟨u, hu, hu₀, huM, hue⟩ :=
    W.exists_global_controlled_regularized hη d (clippedTiltControl s T a C w) hmeas
      (by positivity : 0 ≤ (2 * |a|) * R) (abs_clippedTiltControl_le C hR hbound)
  exact ⟨B, C, u, hBm, hBc, hB₀, hBinc, hCc, hCm, hCe, hu, hu₀, huM, hue⟩

end SBM
