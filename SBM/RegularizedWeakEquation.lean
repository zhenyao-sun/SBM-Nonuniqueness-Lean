import SBM.RegularizedWeakNoise
import SBM.RegularizedSourceIntegrability
import SBM.TestedDriftConvolution
import SBM.TestedFreeHeat
import SBM.TestedFieldIntegrability
import SBM.RegularizedCanonicalExperiment

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1900000 in
/-- A regularized mild field with a predictable integrable additive source
satisfies the fixed-test weak equation on the same white noise. -/
theorem WhiteNoise.exists_regularized_testedWeakEquation (W : WhiteNoise F) {η : ℝ}
    (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (u source : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hSource : Measurable[F.predictable] (fun z : Ω × SpaceTime => source z.1 z.2.1 z.2.2))
    (hSrc : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => source ω p.1 p.2) intensity)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 < t)
    {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ∈ Icc 0 t →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hMild : ∀ s ∈ Ioc 0 t, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u s x ∧
      ∀ᵐ ω ∂P, u ω s x = heatFlow f s x + W.walshIntegral.integral g ω +
        driftConvolution source ω s x) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < t then
        φ z.2.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2) else 0) ∧
      ∀ᵐ ω ∂P, (∫ x, φ x * u ω t x) =
        (∫ x, φ x * f x) + W.walshIntegral.integral N ω +
        (1 / 2) * (∫ s in 0..t, ∫ x, deriv (deriv φ) x * u ω s x) +
        ∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * source ω p.1 p.2 ∂intensity := by
  let d : BoundedPredictableField F := BoundedPredictableField.freeHeat f hf hBf
  let noisePart : Field Ω := fun ω s x => u ω s x - d.val ω s x - driftConvolution source ω s x
  obtain ⟨N, hN, hNoise⟩ := W.exists_regularized_weakNoise_test hη d u source hu hSource
    hφ hφ₁ hφ₂ hΔ hB hD hE ht hM hU (fun s hs x => by
      simpa only [d, BoundedPredictableField.freeHeat, if_pos hs.1.le] using hMild s hs x)
  refine ⟨N, hN, ?_⟩
  let ψ := deriv (deriv φ)
  have hφm := hφ.continuous.measurable
  have hψm : Measurable ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
  have hUm := hu.mono F.predictable_le le_rfl
  have hFirst (p : SpaceTime) (hp : p.1 ∈ Icc 0 t) : Integrable (fun ω => u ω p.1 p.2) P ∧
      (∫ ω, |u ω p.1 p.2| ∂P) ≤ 1 + M := by
    have hm : AEStronglyMeasurable (fun ω => u ω p.1 p.2) P :=
      (hUm.comp (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable
    have hi := (memLp_two_iff_integrable_sq hm).mpr (hU p hp).1
    have hInt := hi.integrable (by norm_num)
    refine ⟨hInt, ?_⟩
    calc
      _ ≤ ∫ ω, 1 + u ω p.1 p.2 ^ 2 ∂P := by
        apply integral_mono hInt.abs ((integrable_const _).add (hU p hp).1)
        intro ω
        change |u ω p.1 p.2| ≤ 1 + u ω p.1 p.2 ^ 2
        nlinarith [sq_abs (u ω p.1 p.2), sq_nonneg (|u ω p.1 p.2| - 1 / 2)]
      _ ≤ _ := by rw [integral_add (integrable_const _) (hU p hp).1]; simpa using (hU p hp).2
  have hSlab : Ioc 0 t ⊆ Icc 0 t := fun _ hs => ⟨hs.1.le, hs.2⟩
  have hTests := ae_integrable_testedField_on_of_firstMoment u hUm ht.le hSlab hFirst hφm hφ₁
  have hGen := ae_integrable_testedField_on_of_firstMoment u hUm ht.le hSlab hFirst hψm hΔ
  have hdm := hSource.mono F.predictable_le le_rfl
  filter_upwards [hNoise, hSrc, hTests.1 t ⟨ht.le, le_rfl⟩, hGen.2] with ω hW hqI hUt hUg
  let q (p : SpaceTime) := source ω p.1 p.2
  let Z (s x : ℝ) := driftConvolution source ω s x
  have hqm : Measurable q := hdm.comp ((measurable_const (a := ω)).prodMk measurable_id)
  have hq : Integrable q intensity := hqI
  have hDHeat (s : ℝ) (hs : 0 ≤ s) (x : ℝ) : d.val ω s x =
      heatFlow f s x := by simp [d, BoundedPredictableField.freeHeat, hs]
  have hSplit {g : ℝ → ℝ} (hgm : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
      (s : ℝ) (hs : 0 ≤ s) (hUs : Integrable (fun x => g x * u ω s x)) :
      (∫ x, g x * noisePart ω s x) = (∫ x, g x * u ω s x) -
        (∫ x, g x * heatFlow f s x) - ∫ x, g x * Z s x := by
    have hFree := integrable_testedFreeHeat hfI hgm hC s
    have hDrift : Integrable (fun x => g x * Z s x) := integrable_testedDriftConvolution hgm hC s hqm hq
    have hSub : Integrable (fun x => g x * u ω s x - g x * heatFlow f s x) := hUs.sub hFree
    calc
      _ = ∫ x, (g x * u ω s x - g x * heatFlow f s x) - g x * Z s x := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change g x * (u ω s x - d.val ω s x - Z s x) = _
          rw [hDHeat _ hs]
          ring
      _ = _ := by rw [integral_sub hSub hDrift, integral_sub hUs hFree]
  have hSplitT := hSplit hφm hB t ht.le hUt
  have hSplitTime : (∫ s in 0..t, ∫ x, ψ x * noisePart ω s x) =
      (∫ s in 0..t, ∫ x, ψ x * u ω s x) - (∫ s in 0..t, ∫ x, ψ x * heatFlow f s x) -
        ∫ s in 0..t, ∫ x, ψ x * Z s x := by
    have hFree := intervalIntegrable_testedFreeHeat hf hfI hψm hE ht.le
    have hDrift : IntervalIntegrable (fun s => ∫ x, ψ x * Z s x) volume 0 t :=
      intervalIntegrable_testedDriftConvolution hψm hE ht.le hqm hq
    calc
      _ = ∫ s in 0..t, ((∫ x, ψ x * u ω s x) - (∫ x, ψ x * heatFlow f s x)) -
          ∫ x, ψ x * Z s x := by
        rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
        apply integral_congr_ae
        filter_upwards [hUg.1, ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs hs'
        exact hSplit hψm hE s hs'.1.le hs
      _ = _ := by rw [intervalIntegral.integral_sub (hUg.2.sub hFree) hDrift,
        intervalIntegral.integral_sub hUg.2 hFree]
  have hFree := testedFreeHeat_eq_initial_add_generator hf hfI hφ hB hD hE ht.le
  have hDrift := testedDriftConvolution_eq_source_add_generator hφ hB hD hE ht.le hqm hq
  change (∫ x, φ x * Z t x) = _ + (1 / 2) * ∫ s in 0..t, ∫ x, ψ x * Z s x at hDrift
  change (∫ x, φ x * noisePart ω t x) = _ + (1 / 2) * ∫ s in 0..t, ∫ x, ψ x * noisePart ω s x at hW
  rw [hSplitT, hSplitTime] at hW
  linarith

/-- A tent-start controlled regularized mild solution with a compact
source control satisfies the fixed-test weak equation. -/
theorem RegularizedReplayState.exists_testedWeakEquation {W : WhiteNoise F} {η : ℝ}
    (hη : 0 ≤ η) (U : RegularizedReplayState W η (BoundedPredictableField.tentHeat F))
    {T A : ℝ} (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → U.control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 < t) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < t then
        φ z.2.2 * regularizedCoeff η (U.field z.1 z.2.1 z.2.2) else 0) ∧
      ∀ᵐ ω ∂P, (∫ x, φ x * U.field ω t x) =
        (∫ x, φ x * tent x) + W.walshIntegral.integral N ω +
        (1 / 2) * (∫ s in 0..t, ∫ x, deriv (deriv φ) x * U.field ω s x) +
        ∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) *
          regularizedDriftSource η U.control U.field ω p.1 p.2 ∂intensity := by
  obtain ⟨_, hSrc⟩ := U.integrableSource_of_support hη hSupp
  obtain ⟨_, hM, hU⟩ := U.moments t
  have hTent : Integrable tent := continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport
  refine W.exists_regularized_testedWeakEquation hη continuous_tent.measurable hTent
    (fun x => by rw [abs_of_nonneg (tent_nonneg x)]; exact tent_le_one x) U.field
    (regularizedDriftSource η U.control U.field) U.field_predictable
    (predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable)
    hSrc hφ hφ₁ hφ₂ hΔ hB hD hE ht hM (fun p hp => hU p hp.2) ?_
  intro s hs x
  obtain ⟨g, hg, he⟩ := U.mild s hs.1 x
  exact ⟨g, hg, by simpa [BoundedPredictableField.tentHeat, BoundedPredictableField.freeHeat, hs.1.le] using he⟩

end SBM
