import SBM.SelectionObservationPath
import SBM.SelectionLimit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SBM.SelectionSeparationLawBridge

open SBM SBM.SelectionLimit SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

/-- Push the signed atom-screen moment to the reference profile law
in the normalization used by the physical screen estimate. -/
theorem signed_atom_screen_lintegral_profile_law {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]
    {P : Measure Ω} {Q : Measure WeightedProfile} {W : Ω → WeightedProfile}
    {U : Ω → ℝ → ℝ} {q ell tilt c : ℝ} {G : ℝ → ℝ} (hG : Measurable G)
    (hLaw : HasLaw W Q P)
    (hU : ∀ᵐ ω ∂P, ∀ y, fieldValue (W ω) y = U ω y) :
    (∫⁻ w, ENNReal.ofReal (baseDensity q ell w c *
      Real.exp (tilt * ∫ y, G y * fieldValue w y)) ∂Q) =
      ∫⁻ ω, ENNReal.ofReal (q^(2*ell) * U ω c *
        Real.exp (-(q*U ω c-∫ y, (tilt*G y)*U ω y))) ∂P := by
  let g (w : WeightedProfile) := ∫ y, G y * fieldValue w y
  have hg : Measurable g := by
    have h := ((hG.comp measurable_snd).mul continuous_fieldValue.measurable).stronglyMeasurable
    exact h.integral_prod_right'.measurable
  have hf : Measurable (fun w => ENNReal.ofReal
      (baseDensity q ell w c * Real.exp (tilt*g w))) :=
    (((continuous_baseDensity q ell).comp (continuous_id.prodMk continuous_const)).measurable.mul
      (Real.continuous_exp.measurable.comp (hg.const_mul tilt))).ennreal_ofReal
  refine (hLaw.lintegral_comp hf.aemeasurable).symm.trans (lintegral_congr_ae ?_)
  filter_upwards [hU] with ω hw
  have he : (∫ y, (tilt*G y)*U ω y) = tilt*g (W ω) := by
    simp_rw [mul_assoc,← hw]
    rw [integral_const_mul]
  change ENNReal.ofReal (baseDensity q ell (W ω) c * Real.exp (tilt*g (W ω))) = _
  rw [baseDensity,hw,he,show -(q*U ω c-tilt*g (W ω)) = -q*U ω c+tilt*g (W ω) by ring,
    Real.exp_add]
  congr 1
  ring

/-- The bounded observation test vanishes when the observed fields agree. -/
theorem pathSeparationTest_eq_zero_of_observe_eq {K : ℝ} (hK : 0 ≤ K)
    {p : WeightedPath × WeightedPath} (h : observePath p.1 = observePath p.2) :
    pathSeparationTest K hK p = 0 := by
  simp only [pathSeparationTest_apply,observationDistance,h,sub_self,norm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),min_eq_left hK]

/-- A positive bounded test of the weak-limit path law rules out
indistinguishability without an unbounded moment assumption on the limit. -/
theorem not_indistinguishable_of_positive_path_test {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSpace (WeightedPath × WeightedPath)]
    [OpensMeasurableSpace (WeightedPath × WeightedPath)]
    {P : Measure Ω} {Q : Measure (WeightedPath × WeightedPath)}
    {X Y : Ω → WeightedPath} {u v : Field Ω} {K : ℝ} (hK : 0 ≤ K)
    (hLaw : HasLaw (fun ω => (X ω,Y ω)) Q P)
    (hObs : ∀ᵐ ω ∂P, ∀ p : observationRectangle,
      observePath (X ω) p = u ω p.val.1 p.val.2 ∧
      observePath (Y ω) p = v ω p.val.1 p.val.2)
    (hpos : 0 < ∫ p, pathSeparationTest K hK p ∂Q) :
    ¬ Indistinguishable P u v := by
  intro hEq
  have hzero : (fun ω => pathSeparationTest K hK (X ω,Y ω)) =ᵐ[P] fun _ => 0 := by
    filter_upwards [hObs,hEq] with ω hObs' hEq'
    apply pathSeparationTest_eq_zero_of_observe_eq hK
    ext p
    exact (hObs' p).1.trans ((hEq' p.val.1 (observationTime p).property p.val.2).trans (hObs' p).2.symm)
  have hm := (pathSeparationTest K hK).continuous.aestronglyMeasurable (μ := Q)
  have hLawInt := hLaw.integral_comp hm
  change (∫ ω, pathSeparationTest K hK (X ω,Y ω) ∂P) = _ at hLawInt
  rw [integral_congr_ae hzero,integral_zero] at hLawInt
  exact (lt_irrefl 0) (hpos.trans_le hLawInt.symm.le)

end SBM.SelectionSeparationLawBridge
