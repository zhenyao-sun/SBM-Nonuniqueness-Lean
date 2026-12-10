import SBM.TemperedTestFunctionals
import SBM.RegularizedWeakMartingale
import SBM.RegularizedSourceIntegrability

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

attribute [local irreducible] TemperedPathSpace.testedValue

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

private theorem measurable_temperedValue :
    Measurable (fun p : TemperedPathSpace × (ℝ × ℝ) => p.1.testedValue p.2.1 p.2.2) :=
  TemperedPathSpace.continuous_testedValue.measurable

private theorem measurable_versionField (A : Ω → TemperedPathSpace) (hA : Measurable A) :
    Measurable (fun z : Ω × SpaceTime => (A z.1).testedValue z.2.1 z.2.2) :=
  measurable_temperedValue.comp (hA.prodMap measurable_id)

set_option maxHeartbeats 1800000 in
/-- Pointwise almost-sure version agreement gives agreement of each
fixed-time spatial pairing. -/
theorem testedPathPairing_ae_eq_of_version
    (A : Ω → TemperedPathSpace) (hA : Measurable A) (U : Field Ω)
    (hU : Measurable (fun z : Ω × SpaceTime => U z.1 z.2.1 z.2.2))
    {t : ℝ}
    (hVersion : ∀ x : ℝ, (fun ω => (A ω).testedValue t x) =ᵐ[P] fun ω => U ω t x)
    (θ φ : ℝ → ℝ) [SigmaFinite P] :
    (fun ω => testedPathPairing θ φ (A ω) t) =ᵐ[P]
      fun ω => ∫ x, φ x * θ (U ω t x) := by
  let V (z : Ω × ℝ) := (A z.1).testedValue t z.2
  let D (z : Ω × ℝ) := U z.1 t z.2
  have hCoords : Measurable (fun z : Ω × ℝ => (z.1, (t, z.2)) : Ω × ℝ → Ω × SpaceTime) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hV : Measurable V := (measurable_versionField A hA).comp hCoords
  have hD : Measurable D := hU.comp hCoords
  have hMeas : MeasurableSet {z : Ω × ℝ | V z = D z} := measurableSet_eq_fun hV hD
  have hSec : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ ω ∂P, V (ω, x) = D (ω, x) :=
    ae_of_all _ hVersion
  have h : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure ℝ), V (ω, x) = D (ω, x) :=
    (Measure.ae_ae_comm (p := fun ω x => V (ω, x) = D (ω, x)) hMeas).2 hSec
  filter_upwards [h] with ω hω
  exact integral_congr_ae (hω.mono fun x hx => congrArg (fun y => φ x * θ y) hx)

set_option maxHeartbeats 1800000 in
/-- The same deterministic version agreement passes through a finite
time interval and the spatial pairing. -/
theorem testedPathTimeIntegral_ae_eq_of_version
    (A : Ω → TemperedPathSpace) (hA : Measurable A) (U : Field Ω)
    (hU : Measurable (fun z : Ω × SpaceTime => U z.1 z.2.1 z.2.2))
    {T : ℝ} (hT : 0 ≤ T)
    (hVersion : ∀ t > 0, ∀ x : ℝ, (fun ω => (A ω).testedValue t x) =ᵐ[P] fun ω => U ω t x)
    {θ φ : ℝ → ℝ} (hθ : Measurable θ) (hφ : Measurable φ)
    [SigmaFinite P] :
    (fun ω => testedPathTimeIntegral θ φ T (A ω)) =ᵐ[P]
      fun ω => ∫ t in 0..T, ∫ x, φ x * θ (U ω t x) := by
  let V (z : Ω × ℝ) := testedPathPairing θ φ (A z.1) z.2
  let D (z : Ω × ℝ) := ∫ x, φ x * θ (U z.1 z.2 x)
  have hCoords : Measurable (fun z : (Ω × ℝ) × ℝ => (z.1.1, (z.1.2, z.2)) :
      (Ω × ℝ) × ℝ → Ω × SpaceTime) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hV : Measurable V := by
    have hF : Measurable (fun z : (Ω × ℝ) × ℝ => φ z.2 * θ ((A z.1.1).testedValue z.1.2 z.2)) :=
      (hφ.comp measurable_snd).mul (hθ.comp ((measurable_versionField A hA).comp hCoords))
    change Measurable (fun z : Ω × ℝ => ∫ x, φ x * θ ((A z.1).testedValue z.2 x))
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hD : Measurable D := by
    change Measurable (fun z : Ω × ℝ => ∫ x, φ x * θ (U z.1 z.2 x))
    have hF : Measurable (fun z : (Ω × ℝ) × ℝ => φ z.2 * θ (U z.1.1 z.1.2 z.2)) :=
      (hφ.comp measurable_snd).mul (hθ.comp (hU.comp hCoords))
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hSec : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T),
      (fun ω => V (ω,t)) =ᵐ[P] fun ω => D (ω,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact testedPathPairing_ae_eq_of_version A hA U hU (hVersion t ht.1) θ φ
  have h := (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℝ).restrict (Ioc 0 T))
    (p := fun ω t => V (ω, t) = D (ω, t)) (measurableSet_eq_fun hV hD)).2 hSec
  filter_upwards [h] with ω hω
  rw [testedPathTimeIntegral_eq_intervalIntegral θ φ hT, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  exact integral_congr_ae hω

omit [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace] in
private theorem testedSource_eq_primitive {D : SpaceTime → ℝ} (hD : Integrable D intensity)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * D p ∂intensity) =
      ∫ s in (0 : ℝ)..t, ∫ x, φ x * D (s, x) := by
  let S := Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ)
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hFun : (fun p : SpaceTime => (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * D p) =
      S.indicator (fun p => φ p.2 * D p) := by
    funext p
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · exact by simp only [if_pos hp, indicator_of_mem (show p ∈ S from ⟨hp, mem_univ _⟩)]
    · exact by simp only [if_neg hp, zero_mul, indicator_of_notMem (show p ∉ S from fun h => hp h.1)]
  have hRestrict : intensity.restrict S = ((volume : Measure ℝ).restrict (Ioo 0 t)).prod volume := by
    unfold S
    rw [intensity_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (fun _ h => h.1)]
  have hI : Integrable (fun p : SpaceTime => φ p.2 * D p) intensity :=
    hD.bdd_mul (hφ.comp measurable_snd).aestronglyMeasurable
      ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hB p.2⟩
  have hR := hI.restrict (s := S)
  rw [hRestrict] at hR
  rw [hFun, integral_indicator hS, hRestrict, integral_prod _ hR,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

variable [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- Subtracting the tested drift of the true chronological source from
the tempered path pairing recovers the tested Walsh martingale. -/
theorem RegularizedReplayState.exists_temperedTestedMartingale
    {W : WhiteNoise F} {η : ℝ} (hη : 0 ≤ η)
    (U : RegularizedReplayState W η (BoundedPredictableField.tentHeat F))
    (A : Ω → TemperedPathSpace) (hA : Measurable A)
    (hVersion : ∀ t > 0, ∀ x : ℝ, (fun ω => (A ω).testedValue t x) =ᵐ[P] fun ω => U.field ω t x)
    {T R : ℝ} (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R → U.control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {H : ℝ} (hH : 0 < H) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < H then
        φ z.2.2 * regularizedCoeff η (U.field z.1 z.2.1 z.2.2) else 0) ∧
      Martingale (W.walshProcess N) F.filtration P ∧
      ∀ t ∈ Ioc 0 H,
        (fun ω => testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) t (A ω)) =ᵐ[P]
          fun ω => W.walshProcess N t ω +
            ∫ r in 0..t, ∫ x, φ x * regularizedDriftSource η U.control U.field ω r x := by
  obtain ⟨N, hN, hMart, hEq⟩ :=
    U.exists_testedWeakMartingale hη hSupp hφ hφ₁ hφ₂ hΔ hB hD hE hH
  have hU := U.field_predictable.mono F.predictable_le le_rfl
  refine ⟨N, hN, hMart, ?_⟩
  intro t ht
  have hPair := testedPathPairing_ae_eq_of_version A hA U.field hU (hVersion t ht.1) id φ
  have hΔc : Continuous (deriv (deriv φ)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (hφ.continuous_iteratedDeriv 2 le_rfl)
  have hTime := testedPathTimeIntegral_ae_eq_of_version A hA U.field hU ht.1.le hVersion
    (θ := id) measurable_id hΔc.measurable
  filter_upwards [hEq t ht, hPair, hTime, (U.integrableSource_of_support hη hSupp).2] with ω hE' hp hc hi
  simp only [id_eq] at hp hc
  rw [testedPathDrift, hp, hc, hE', testedSource_eq_primitive hi hφ.continuous.measurable hB ht.1.le]
  ring

end SBM
