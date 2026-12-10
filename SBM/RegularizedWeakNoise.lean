import SBM.RegularizedReplayState
import SBM.RegularizedMoments
import SBM.WalshTestedField

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Remove the deterministic initial heat flow and the source
convolution from a controlled regularized field. -/
noncomputable def RegularizedReplayState.noisePart {W : WhiteNoise F} {η : ℝ}
    {d : BoundedPredictableField F} (U : RegularizedReplayState W η d) : Field Ω :=
  fun ω t x => U.field ω t x - d.val ω t x -
    driftConvolution (regularizedDriftSource η U.control U.field) ω t x

set_option maxHeartbeats 1250000 in
/-- The regularized mild noise part satisfies the tested weak heat
equation, including with an independently prescribed predictable source. -/
theorem WhiteNoise.exists_regularized_weakNoise_test (W : WhiteNoise F) {η : ℝ}
    (hη : 0 ≤ η) (d : BoundedPredictableField F) (u source : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hSource : Measurable[F.predictable] (fun z : Ω × SpaceTime => source z.1 z.2.1 z.2.2))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 < t)
    {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ∈ Icc 0 t →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hMild : ∀ s ∈ Ioc 0 t, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u s x ∧
      ∀ᵐ ω ∂P, u ω s x = d.val ω s x + W.walshIntegral.integral g ω +
        driftConvolution source ω s x) :
    let S : Field Ω := fun ω s x => u ω s x - d.val ω s x - driftConvolution source ω s x
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < t then
        φ z.2.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2) else 0) ∧
      ∀ᵐ ω ∂P, (∫ x, φ x * S ω t x) = W.walshIntegral.integral N ω +
        (1 / 2) * ∫ s in 0..t, ∫ x, deriv (deriv φ) x * S ω s x := by
  let σ (z : Ω × SpaceTime) := regularizedCoeff η (u z.1 z.2.1 z.2.2)
  let c := (timeCut Ω t).indicator σ
  have hσ : Measurable[F.predictable] σ := by
    unfold σ regularizedCoeff
    exact (Real.continuous_sqrt.measurable.comp ((hu.max measurable_const).add_const η)).sub_const _
  have hc : Measurable[F.predictable] c := hσ.indicator (F.predictable_timeCut t)
  have hcm := hc.mono F.predictable_le le_rfl
  have hcover (p : SpaceTime) :
      Integrable (fun ω => c (ω, p) ^ 2) P ∧ (∫ ω, c (ω, p) ^ 2 ∂P) ≤ 1 + M := by
    by_cases hp : p.1 ∈ Ioc 0 t
    · have he (ω : Ω) : c (ω, p) = σ (ω, p) :=
        indicator_of_mem (show (ω, p) ∈ timeCut Ω t from ⟨mem_univ _, hp, mem_univ _⟩) _
      have hle (ω : Ω) : c (ω, p) ^ 2 ≤ 1 + u ω p.1 p.2 ^ 2 := by
        rw [he]
        apply (regularizedCoeff_sq_le_abs hη _).trans
        have ha := abs_nonneg (u ω p.1 p.2)
        nlinarith [sq_abs (u ω p.1 p.2), sq_nonneg (|u ω p.1 p.2| - 1 / 2)]
      have hUi := (hU p ⟨hp.1.le, hp.2⟩).1
      have hBi : Integrable (fun ω => 1 + u ω p.1 p.2 ^ 2) P := (integrable_const _).add hUi
      have hm : Measurable (fun ω => c (ω, p)) := hcm.comp (measurable_id.prodMk (measurable_const (a := p)))
      have hci := hBi.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle ω)
      refine ⟨hci, (integral_mono hci hBi hle).trans ?_⟩
      rw [integral_add (integrable_const _) hUi]
      simpa using (hU p ⟨hp.1.le, hp.2⟩).2
    · have he (ω : Ω) : c (ω, p) = 0 :=
        indicator_of_notMem (show (ω, p) ∉ timeCut Ω t from fun h => hp h.2.1) _
      simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, by positivity⟩
  let hi (p : SpaceTime) := (hcover p).1
  let hb (p : SpaceTime) := (hcover p).2
  let g (p : ℝ≥0 × ℝ) := PredictableL2.ofHeatWeight p.1.coe_nonneg p.2 c hc hi hb
  let S : Field Ω := fun ω s x => u ω s x - d.val ω s x - driftConvolution source ω s x
  have hS := ((hu.sub d.predictable).sub (F.predictable_driftConvolution source hSource)).mono F.predictable_le le_rfl
  have he (s : ℝ) (hs : s ∈ Ioc 0 t) (x : ℝ) :
      (W.walshIntegral.integral (g (s.toNNReal, x)) : Ω → ℝ) =ᵐ[P] fun ω => S ω s x := by
    obtain ⟨q, hq, hMild⟩ := hMild s hs x
    have hval : (g (s.toNNReal, x)).val = q.val := by
      funext z
      rw [hq]
      change convolutionKernel s.toNNReal x z.2 * c z = convolutionKernel s x z.2 * σ z
      rw [Real.coe_toNNReal _ hs.1.le]
      by_cases hz : 0 < z.2.1 ∧ z.2.1 < s
      · have hz' : z ∈ timeCut Ω t := ⟨mem_univ _, ⟨hz.1, hz.2.le.trans hs.2⟩, mem_univ _⟩
        rw [show c z = σ z from indicator_of_mem hz' _]
      · simp [convolutionKernel, hz]
    have hEq : W.walshIntegral.integral (g (s.toNNReal, x)) = W.walshIntegral.integral q := by
      simpa only [one_mul, zero_mul, add_zero, one_smul, zero_smul] using
        W.walshIntegral.linear 1 0 q q (g (s.toNNReal, x)) (ae_of_all _ fun z => by simp [hval])
    rw [hEq]
    filter_upwards [hMild] with ω hω
    change _ = u ω s x - d.val ω s x - driftConvolution source ω s x
    rw [hω]
    ring
  let N := PredictableL2.ofDirectSpatialTest φ hφ.continuous.measurable hφ₂ t c hc hi hb
  refine ⟨N, ?_, W.testedField_weak_heat hφ hφ₁ hφ₂ hΔ hB hD hE ht c hc (by positivity) hi hb g
    (fun _ _ => rfl) (S := S) hS he⟩
  intro z
  change (if 0 < z.2.1 ∧ z.2.1 < t then φ z.2.2 else 0) * c z = _
  by_cases hz : 0 < z.2.1 ∧ z.2.1 < t
  · have hz' : z ∈ timeCut Ω t := ⟨mem_univ _, ⟨hz.1, hz.2.le⟩, mem_univ _⟩
    simp only [if_pos hz, show c z = σ z from indicator_of_mem hz' _, σ]
  · simp only [if_neg hz, zero_mul]

/-- The noise-part tested equation for the original controlled replay. -/
theorem RegularizedReplayState.exists_weakNoise_test {W : WhiteNoise F} {η : ℝ}
    (hη : 0 ≤ η) {d : BoundedPredictableField F} (U : RegularizedReplayState W η d)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 < t) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < t then
        φ z.2.2 * regularizedCoeff η (U.field z.1 z.2.1 z.2.2) else 0) ∧
      ∀ᵐ ω ∂P, (∫ x, φ x * U.noisePart ω t x) = W.walshIntegral.integral N ω +
        (1 / 2) * ∫ s in 0..t, ∫ x, deriv (deriv φ) x * U.noisePart ω s x := by
  obtain ⟨_, hM, hU⟩ := U.moments t
  exact W.exists_regularized_weakNoise_test hη d U.field
    (regularizedDriftSource η U.control U.field) U.field_predictable
    (predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable)
    hφ hφ₁ hφ₂ hΔ hB hD hE ht hM (fun p hp => hU p hp.2) (fun s hs x => U.mild s hs.1 x)

end SBM
