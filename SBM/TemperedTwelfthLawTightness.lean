import SBM.TemperedMarginalMomentTightness

open MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- Squared twelfth-order norms with the anisotropic heat scaling. These
are the norm bounds naturally returned by the Walsh mixed-energy estimate. -/
def TemperedTwelfthRectangleNormBounds {ι : Type*} [MeasurableSpace TemperedPathSpace]
    (P : ι → Measure TemperedPathSpace) : Prop :=
  ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) N, ∀ x,
      eLpNorm (fun u ↦ u.testedValue t x) 12 (P i) ^ 2 ≤ ENNReal.ofReal K) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) N, ∀ s ∈ Icc (0 : ℝ) N, ∀ x y,
      eLpNorm (fun u ↦ u.testedValue t x - u.testedValue s y) 12 (P i) ^ 2 ≤
        ENNReal.ofReal (K * (|x - y| + Real.sqrt |t - s|)))

private theorem lintegral_abs_twelfth_le_of_sq_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm f 12 P ^ 2 ≤ ENNReal.ofReal K) :
    (∫⁻ ω, ENNReal.ofReal (|f ω| ^ (12 : ℝ)) ∂P) ≤ ENNReal.ofReal (K ^ 6) := by
  have he : (∫⁻ ω, ENNReal.ofReal (|f ω| ^ (12 : ℝ)) ∂P) = eLpNorm f 12 P ^ (12 : ℕ) := by
    have hpt (ω : Ω) : ENNReal.ofReal (|f ω| ^ (12 : ℝ)) = ‖f ω‖ₑ ^ (12 : ℝ) := by
      rw [Real.rpow_ofNat, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs,
        ofReal_norm_eq_enorm, ENNReal.rpow_ofNat]
    simp_rw [hpt]
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (12 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using
      lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := f) (μ := P) (q := 12) (by norm_num)
  rw [he, ENNReal.ofReal_pow hK, show (12 : ℕ) = 2 * 6 by decide, pow_mul]
  exact pow_le_pow_left' h 6

/-- Raising the squared norm bounds to the sixth power yields exactly the
archived rectangle moment hypothesis at p = 12. -/
theorem TemperedTwelfthRectangleNormBounds.to_archivedMarginalRectangleMoments {ι : Type*}
    [MeasurableSpace TemperedPathSpace] {P : ι → Measure TemperedPathSpace}
    (h : TemperedTwelfthRectangleNormBounds P) : ArchivedMarginalRectangleMoments P 12 := by
  intro N
  obtain ⟨K, hK, hpoint, hinc⟩ := h N
  refine ⟨K ^ 6, by positivity, ?_, ?_⟩
  · intro i t ht x
    exact lintegral_abs_twelfth_le_of_sq_eLpNorm hK (hpoint i t ht x)
  · intro i t ht s hs x y
    let A := |x - y| ^ (1 / 2 : ℝ)
    let B := |t - s| ^ (1 / 4 : ℝ)
    have hA : A = Real.sqrt |x - y| := (Real.sqrt_eq_rpow _).symm
    have hAsq : A ^ 2 = |x - y| := by rw [hA, Real.sq_sqrt (abs_nonneg _)]
    have hBsq : B ^ 2 = Real.sqrt |t - s| := by
      rw [Real.sqrt_eq_rpow]
      dsimp [B]
      rw [← Real.rpow_mul_natCast (abs_nonneg _)]
      norm_num
    have hAB : |x - y| + Real.sqrt |t - s| ≤ (A + B) ^ 2 := by
      rw [← hAsq, ← hBsq]
      nlinarith [mul_nonneg (show 0 ≤ A from Real.rpow_nonneg (abs_nonneg _) _)
        (show 0 ≤ B from Real.rpow_nonneg (abs_nonneg _) _)]
    have hnorm := (hinc i t ht s hs x y).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hAB hK))
    refine (lintegral_abs_twelfth_le_of_sq_eLpNorm (by positivity) hnorm).trans_eq ?_
    congr 1
    change (K * (A + B) ^ 2) ^ 6 = K ^ 6 * (A + B) ^ (12 : ℝ)
    rw [Real.rpow_ofNat, mul_pow, ← pow_mul]

/-- The squared twelfth-order bounds give marginal tightness in the full
tempered topology. -/
theorem isTightMeasureSet_of_twelfthRectangleNormBounds {ι : Type*}
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {P : ι → Measure TemperedPathSpace} (h : TemperedTwelfthRectangleNormBounds P) :
    IsTightMeasureSet (range P) :=
  isTightMeasureSet_of_archivedMarginalRectangleMoments
    (γ := 1 / 24) (by norm_num) (by norm_num) (by norm_num)
    h.to_archivedMarginalRectangleMoments

/-- For an already centered joint family, apply the squared norm bounds
directly to its two field projections. -/
theorem isTightMeasureSet_temperedJointLaw_of_twelfthRectangleNormBounds
    {ι : Type*} [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    [MeasurableSpace BrownianCoordinatePathSpace] [BorelSpace BrownianCoordinatePathSpace]
    (P : ι → Measure TemperedJointLawSpace)
    (h₁ : TemperedTwelfthRectangleNormBounds (fun i ↦ (P i).map Prod.fst))
    (h₂ : TemperedTwelfthRectangleNormBounds
      (fun i ↦ (P i).map (fun p : TemperedJointLawSpace ↦ p.2.1)))
    (noise : Measure BrownianCoordinatePathSpace) [IsFiniteMeasure noise]
    (hnoise : ∀ i, (P i).map (fun p : TemperedJointLawSpace ↦ p.2.2) = noise) :
    IsTightMeasureSet (range P) := by
  apply isTightMeasureSet_temperedJointLaw_of_fixedNoise noise
  · apply (isTightMeasureSet_of_twelfthRectangleNormBounds h₁).subset
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · apply (isTightMeasureSet_of_twelfthRectangleNormBounds h₂).subset
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hnoise i

/-- The squared twelfth-order bounds give tightness in the full tempered
topology, after any common deterministic path translation. -/
theorem isTightMeasureSet_translate_of_twelfthRectangleNormBounds {ι : Type*}
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {P : ι → Measure TemperedPathSpace} (h : TemperedTwelfthRectangleNormBounds P)
    (v : TemperedPathSpace) : IsTightMeasureSet (range fun i ↦ (P i).map v.translate) :=
  isTightMeasureSet_translate_of_archivedMarginalRectangleMoments
    (γ := 1 / 24) (by norm_num) (by norm_num) (by norm_num)
    h.to_archivedMarginalRectangleMoments v

/-- Two translated reference families with squared twelfth-order norm
budgets suffice for joint tightness when the noise marginal is fixed.
The reference families can carry different indices and translations. -/
theorem isTightMeasureSet_temperedJointLaw_of_translated_twelfthRectangleNormBounds
    {ι₁ ι₂ : Type*} [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    [MeasurableSpace BrownianCoordinatePathSpace] [BorelSpace BrownianCoordinatePathSpace]
    {P₁ : ι₁ → Measure TemperedPathSpace} {P₂ : ι₂ → Measure TemperedPathSpace}
    (hp₁ : TemperedTwelfthRectangleNormBounds P₁) (hp₂ : TemperedTwelfthRectangleNormBounds P₂)
    (v₁ v₂ : TemperedPathSpace) {S : Set (Measure TemperedJointLawSpace)}
    (noise : Measure BrownianCoordinatePathSpace) [IsFiniteMeasure noise]
    (h₁ : (Measure.map Prod.fst) '' S ⊆ range (fun i ↦ (P₁ i).map v₁.translate))
    (h₂ : (Measure.map (fun p : TemperedJointLawSpace ↦ p.2.1)) '' S ⊆
      range (fun i ↦ (P₂ i).map v₂.translate))
    (hnoise : ∀ ν ∈ S, Measure.map (fun p : TemperedJointLawSpace ↦ p.2.2) ν = noise) :
    IsTightMeasureSet S :=
  isTightMeasureSet_temperedJointLaw_of_fixedNoise noise
    ((isTightMeasureSet_translate_of_twelfthRectangleNormBounds hp₁ v₁).subset h₁)
    ((isTightMeasureSet_translate_of_twelfthRectangleNormBounds hp₂ v₂).subset h₂) hnoise

end SBM
