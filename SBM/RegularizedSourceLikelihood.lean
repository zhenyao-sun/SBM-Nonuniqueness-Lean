import SBM.SourceBumpLikelihood
import SBM.PredictableOccupation

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open SelectionSignedSourceMass SelectionSourceBudget

/-- For an actual predictable regularized field, the archived occupation
rate supplies the stop in the affine source-bump likelihood. The
modification of the occupation rate agrees at every time on a single
event of probability one. -/
theorem WhiteNoise.exists_regularizedSource_likelihood
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {s m D e η : ℝ}
    (hs : 0 ≤ s) (hm : 0 < m) (hD : 0 < D) (he : |e| = 1) (hη : 0 < η)
    (x : ℝ) {w : ℝ → ℝ} (hw : Measurable w) (hwi : Integrable w)
    (hunit : (∫ y, w y ^ 2) = 1)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ} (hU : ∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) :
    ∃ G : Ω → ℝ → ℝ, ∃ Y : ℝ → Ω → ℝ, ∃ L : Ω → ℝ,
      let τ := fun ω => sourceStopTime m s D (fun t => Y t ω) (G ω)
      (∀ᵐ ω ∂P, ∀ t, G ω t = proposalRate m x η (fun p => u ω p.1 p.2) w t) ∧
      (∀ ω, IntervalIntegrable (G ω) volume s (s + m)) ∧
      (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Y s =ᵐ[P] 0 ∧
      IsStoppingTime F.filtration τ ∧ Measurable L ∧ Integrable L P ∧
      (∀ ω, 0 ≤ L ω) ∧ (∫ ω, L ω ∂P) = 1 ∧
      IsProbabilityMeasure (likelihoodMeasure P L) ∧ (∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ 3 / 2) ∧
      (L =ᵐ[P] fun ω => denominator e (tilt D) (Real.sqrt m) (Y (τ ω) ω)) ∧
      (∀ t ≤ s + m, P[L | F.filtration t] =ᵐ[P] fun ω =>
        denominator e (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω)) ∧
      ∃ g : PredictableL2 F,
        (g.val = fun z => spatialWeightIntegrand (sourceBump m x w) s (s + m) z.2) ∧
        ∀ t, Y t =ᵐ[P] W.walshProcess g t := by
  let b := sourceBump m x w
  have hbm : Measurable b := by
    unfold b sourceBump
    exact (hw.comp (by fun_prop)).const_mul _
  have hbi : Integrable b := by
    have ha : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    have hi : Integrable (fun y => w (y / Real.sqrt m)) := by
      simpa only [div_eq_inv_mul] using hwi.comp_mul_left' (inv_ne_zero ha)
    exact (hi.comp_sub_right x).const_mul _
  obtain ⟨G, hG, hGm, hGi⟩ :=
    F.exists_occupationRate hs (le_add_of_nonneg_right hm.le) u hu hU hη hbm hbi
  obtain ⟨Y, L, hYm, hYc, hY₀, hτ, hLm, hLi, hL₀, hmean, hLp, hLaw, hLb, hLcond, hg⟩ :=
    W.exists_sourceBump_likelihood hs hm hD he x hw hunit G hGm hGi
  exact ⟨G, Y, L, hG, hGi, hYm, hYc, hY₀, hτ, hLm, hLi, hL₀, hmean,
    hLp, hLb, hLaw, hLcond, hg⟩

end SBM
