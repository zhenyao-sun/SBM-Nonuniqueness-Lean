import SBM.RegularizedReplayResponseWeak
import SBM.SelectionLatticeNegativePartBracket

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- Spatial and time integrated pairings of a regularized field are integrable for integrable tests. -/
theorem PrescribedRegularizedMildOn.test_integrable
    {η T : ℝ} {f : ℝ → ℝ} {b u : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) {t : ℝ} (ht : t ∈ Icc 0 T)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφI : Integrable φ) :
    (∀ᵐ ω ∂P, Integrable (fun x => φ x * u ω t x)) ∧
    (∀ᵐ ω ∂P, (∀ᵐ r ∂volume.restrict (Ioc 0 t), Integrable (fun x => φ x * u ω r x)) ∧
      IntervalIntegrable (fun r => ∫ x, φ x * u ω r x) volume 0 t) := by
  obtain ⟨M, _, hU⟩ := U.moments
  have hu := U.predictable.mono F.predictable_le le_rfl
  have hFirst (p : SpaceTime) (hp : p.1 ∈ Icc 0 t) :
      Integrable (fun ω => u ω p.1 p.2) P ∧ (∫ ω, |u ω p.1 p.2| ∂P) ≤ 1 + M := by
    have hm := hu.comp (measurable_id.prodMk (measurable_const (a := p)))
    have hSq := hU p.1 ⟨hp.1, hp.2.trans ht.2⟩ p.2
    have hi := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hSq.1).integrable (by norm_num)
    refine ⟨hi, (integral_mono hi.abs ((integrable_const (1 : ℝ)).add hSq.1) fun ω => ?_).trans ?_⟩
    · change |u ω p.1 p.2| ≤ 1 + u ω p.1 p.2 ^ 2
      nlinarith [sq_abs (u ω p.1 p.2), sq_nonneg (|u ω p.1 p.2| - 1 / 2)]
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hSq.1, integral_const, measureReal_univ_eq_one, one_smul]
      exact add_le_add_left hSq.2 1
  have hSlab : Ioc 0 t ⊆ Icc 0 t := fun _ h => ⟨h.1.le, h.2⟩
  obtain ⟨hPoint, hTime⟩ := ae_integrable_testedField_on_of_firstMoment u hu ht.1 hSlab hFirst hφ hφI
  exact ⟨hPoint t ⟨ht.1, le_rfl⟩, hTime⟩

/-- The difference of two actual prescribed-forcing fields starting from
the same profile has zero initial test and the exact same-noise Walsh
integrand and source differences. -/
theorem PrescribedRegularizedMildOn.exists_testedWeakDifference
    {η T : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf) {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hSrcB : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hSrcC : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => c ω p.1 p.2) intensity)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < t then
        φ z.2.2 * (regularizedCoeff η (u z.1 z.2.1 z.2.2) - regularizedCoeff η (v z.1 z.2.1 z.2.2)) else 0) ∧
      ∀ᵐ ω ∂P, (∫ x, φ x * (u ω t x - v ω t x)) =
        W.walshIntegral.integral N ω +
        (1 / 2) * (∫ s in 0..t, ∫ x, deriv (deriv φ) x * (u ω s x - v ω s x)) +
        ∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * (b ω p.1 p.2 - c ω p.1 p.2) ∂intensity := by
  obtain ⟨g, hg, hEg⟩ := U.exists_testedWeakEquation hη hf hfI hBf hb hSrcB hφ hφ₁ hφ₂ hΔ hB hD hE ht
  obtain ⟨k, hk, hEk⟩ := V.exists_testedWeakEquation hη hf hfI hBf hc hSrcC hφ hφ₁ hφ₂ hΔ hB hD hE ht
  let N := SelectionLatticeCoordinate.subtractWalshInputs g k
  have hLinear : W.walshIntegral.integral N = W.walshIntegral.integral g - W.walshIntegral.integral k := by
    simpa only [one_mul, neg_one_mul, one_smul, neg_smul, one_smul, ← sub_eq_add_neg] using
      W.walshIntegral.linear 1 (-1) g k N (ae_of_all _ fun z => by
        simp [N, SelectionLatticeCoordinate.subtractWalshInputs, sub_eq_add_neg])
  refine ⟨N, ?_, ?_⟩
  · intro z
    change g.val z - k.val z = _
    rw [hg, hk]
    by_cases hz : 0 < z.2.1 ∧ z.2.1 < t <;> simp [hz, mul_sub]
  let ψ := deriv (deriv φ)
  have hψ : Measurable ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
  have hφm := hφ.continuous.measurable
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hTestU := (U.test_integrable ht' hφm hφ₁).1
  have hTestV := (V.test_integrable ht' hφm hφ₁).1
  have hGenU := (U.test_integrable ht' hψ hΔ).2
  have hGenV := (V.test_integrable ht' hψ hΔ).2
  filter_upwards [hEg, hEk, hTestU, hTestV, hGenU, hGenV, hSrcB, hSrcC,
    Lp.coeFn_sub (W.walshIntegral.integral g) (W.walshIntegral.integral k)] with
    ω heU heV hTu hTv hGu hGv hSb hSc hN
  rw [hLinear, hN, Pi.sub_apply]
  have hEval :
      (∫ x, φ x * (u ω t x - v ω t x)) = (∫ x, φ x * u ω t x) - ∫ x, φ x * v ω t x := by
    simp_rw [mul_sub]
    exact integral_sub hTu hTv
  have hGen :
      (∫ s in 0..t, ∫ x, ψ x * (u ω s x - v ω s x)) =
        (∫ s in 0..t, ∫ x, ψ x * u ω s x) - ∫ s in 0..t, ∫ x, ψ x * v ω s x := by
    calc
      _ = ∫ s in 0..t, ((∫ x, ψ x * u ω s x) - ∫ x, ψ x * v ω s x) := by
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
        apply integral_congr_ae
        filter_upwards [hGu.1, hGv.1] with r hu hv
        simp_rw [mul_sub]
        exact integral_sub hu hv
      _ = _ := intervalIntegral.integral_sub hGu.2 hGv.2
  let a (p : SpaceTime) : ℝ := if 0 < p.1 ∧ p.1 < t then φ p.2 else 0
  have hAm : Measurable a := Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)) (hφm.comp measurable_snd) measurable_const
  have hAb (p : SpaceTime) : ‖a p‖ ≤ B := by
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · simpa [a, hp, Real.norm_eq_abs] using hB p.2
    · simpa [a, hp] using (abs_nonneg (φ p.2)).trans (hB p.2)
  have hSource :
      (∫ p, a p * (b ω p.1 p.2 - c ω p.1 p.2) ∂intensity) =
        (∫ p, a p * b ω p.1 p.2 ∂intensity) - ∫ p, a p * c ω p.1 p.2 ∂intensity := by
    simp_rw [mul_sub]
    exact integral_sub (hSb.bdd_mul hAm.aestronglyMeasurable ⟨B, hAb⟩)
      (hSc.bdd_mul hAm.aestronglyMeasurable ⟨B, hAb⟩)
  change (∫ x, φ x * (u ω t x - v ω t x)) =
    _ + (1 / 2) * (∫ s in 0..t, ∫ x, ψ x * (u ω s x - v ω s x)) +
      (∫ p, a p * (b ω p.1 p.2 - c ω p.1 p.2) ∂intensity)
  rw [hEval, hGen, hSource]
  linarith only [heU, heV]

end SBM
