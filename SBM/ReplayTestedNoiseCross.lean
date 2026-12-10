import SBM.TemperedTestTransfer
import SBM.RationalNoiseWalshCoordinate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}
variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

attribute [local irreducible] TemperedPathSpace.testedValue

/-- The regularized cross-energy with a rational noise coordinate gives
the tested path integral of `φ e ση(U)`, for the rational interval
indicator `e`. The compensation uses the original common noise. -/
theorem RegularizedReplayState.exists_temperedTestedNoiseCross
    {W : WhiteNoise F} {η : ℝ} (hη : 0 ≤ η)
    (U : RegularizedReplayState W η (BoundedPredictableField.tentHeat F))
    (A : Ω → TemperedPathSpace) (hA : Measurable A)
    (hVersion : ∀ t > 0, ∀ x, (fun ω => (A ω).testedValue t x) =ᵐ[P] fun ω => U.field ω t x)
    (B : Ω → BrownianCoordinatePathSpace) (hB : W.HasRationalSpatialNoisePaths B) (k : ℕ)
    {T R H : ℝ} (hH : 0 < H)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R → U.control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ)
    (hφ₂ : Integrable (fun x => φ x ^ 2)) (hΔ : Integrable (deriv (deriv φ)))
    {K D E : ℝ} (hK : ∀ x, |φ x| ≤ K) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) :
    let e : ℝ → ℝ := (rationalSpatialRectangle k 0 H le_rfl hH.le).spatial.indicator (fun _ => 1)
    let L (u : ℝ) (ω : Ω) := testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) u (A ω)
    let S (u : ℝ) (ω : Ω) := ∫ r in 0..u, ∫ x, φ x * regularizedDriftSource η U.control U.field ω r x
    let C (u : ℝ) (ω : Ω) := testedPathTimeIntegral (regularizedCoeff η) (fun x => φ x * e x) u (A ω)
    ∃ M : ℝ → Ω → ℝ,
      Martingale (fun t : ℝ≥0 => M t) F.nonnegativeFiltration P ∧
      (∀ t, Integrable (M t) P) ∧
      ∀ t (ht : t ∈ Ioo 0 H),
        (fun ω => (L t ω - S t ω) * B ω k ⟨t, ht.1.le⟩ - C t ω) =ᵐ[P] M t := by
  intro e L S C
  obtain ⟨N, hN, _, hEq⟩ :=
    U.exists_temperedTestedMartingale hη A hA hVersion hSupp hφ hφ₁ hφ₂ hΔ hK hD hE hH
  obtain ⟨E₀, hE₀, hCoordinate⟩ := W.walshProcess_rationalSpatialCoordinate B hB k hH.le
  refine ⟨W.crossCompensated N E₀, W.crossCompensated_martingale N E₀,
    W.integrable_crossCompensated N E₀, ?_⟩
  intro t ht
  have hσ : Continuous (regularizedCoeff η) :=
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub continuous_const
  have he : Measurable e :=
    measurable_const.indicator (rationalSpatialRectangle k 0 H le_rfl hH.le).measurable_spatial
  have hU := U.field_predictable.mono F.predictable_le le_rfl
  have hC := testedPathTimeIntegral_ae_eq_of_version A hA U.field hU ht.1.le hVersion
    hσ.measurable (hφ.continuous.measurable.mul he)
  have hEnergy : N.crossEnergy E₀ t =ᵐ[P] C t := by
    filter_upwards [N.crossEnergy_ae_eq_integral_crossRate E₀ ht.1.le, hC] with ω hCross hω
    rw [hCross, show C t ω = _ from hω, intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_of_le ht.1.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    unfold PredictableL2.crossRate
    simp only [hN, hE₀, if_pos (show 0 < r ∧ r < H from ⟨hr.1, hr.2.trans_lt ht.2⟩),
      if_pos (show r ∈ Ioc 0 H from ⟨hr.1, hr.2.trans ht.2.le⟩)]
    congr 1
    funext x
    ring
  filter_upwards [hEq t ⟨ht.1, ht.2.le⟩, hCoordinate t ⟨ht.1.le, ht.2.le⟩, hEnergy] with ω hL hBω hEnergy
  change L t ω = W.walshProcess N t ω + S t ω at hL
  change (L t ω - S t ω) * B ω k ⟨t, ht.1.le⟩ - C t ω =
    W.walshProcess N t ω * W.walshProcess E₀ t ω - N.crossEnergy E₀ t ω
  rw [hL, hBω, hEnergy]
  ring

end SBM
