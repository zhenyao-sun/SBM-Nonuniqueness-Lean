import SBM.RegularizedWeakEquation
import SBM.WalshCrossRate

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private theorem ae_time_ne (s : ℝ) : ∀ᵐ p ∂intensity, p.1 ≠ s := by
  rw [ae_iff]
  have hnull : ((volume : Measure ℝ).prod volume) ({s} ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hnull' : intensity ({s} ×ˢ (univ : Set ℝ)) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans hnull.le) bot_le
  have hsub : {p : SpaceTime | ¬ p.1 ≠ s} ⊆ {s} ×ˢ (univ : Set ℝ) := by
    intro p hp
    exact ⟨mem_singleton_iff.mpr (not_not.mp hp), mem_univ _⟩
  exact measure_mono_null hsub hnull'

/-- At a fixed horizon, all earlier weak tests are evaluations of one
Walsh martingale with the same spatial test. -/
theorem RegularizedReplayState.exists_testedWeakMartingale {W : WhiteNoise F} {η : ℝ} (hη : 0 ≤ η)
    (U : RegularizedReplayState W η (BoundedPredictableField.tentHeat F))
    {T A : ℝ} (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-A) A → U.control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ)))
    {B D E : ℝ} (hB : ∀ x, |φ x| ≤ B) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {H : ℝ} (hH : 0 < H) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if 0 < z.2.1 ∧ z.2.1 < H then
        φ z.2.2 * regularizedCoeff η (U.field z.1 z.2.1 z.2.2) else 0) ∧
      Martingale (W.walshProcess N) F.filtration P ∧
      ∀ t ∈ Ioc 0 H, ∀ᵐ ω ∂P, (∫ x, φ x * U.field ω t x) =
        (∫ x, φ x * tent x) + W.walshProcess N t ω +
        (1 / 2) * (∫ s in 0..t, ∫ x, deriv (deriv φ) x * U.field ω s x) +
        ∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) *
          regularizedDriftSource η U.control U.field ω p.1 p.2 ∂intensity := by
  obtain ⟨N, hN, _⟩ := U.exists_testedWeakEquation hη hSupp hφ hφ₁ hφ₂ hΔ hB hD hE hH
  refine ⟨N, hN, W.walshProcess_martingale N, ?_⟩
  intro t ht
  obtain ⟨n, hn, hWeak⟩ := U.exists_testedWeakEquation hη hSupp hφ hφ₁ hφ₂ hΔ hB hD hE ht.1
  have hae : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≠ t := by
    have hm : MeasurableSet {z : Ω × SpaceTime | z.2.1 ≠ t} := (measurable_snd.fst (measurableSet_singleton t)).compl
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ fun _ => ae_time_ne t)
  have hVal : (N.restrictTime t).val =ᵐ[noiseProductMeasure P] n.val := by
    filter_upwards [hae] with z hz
    rw [hn]
    change (timeCut Ω t).indicator N.val z = _
    by_cases h : 0 < z.2.1 ∧ z.2.1 < t
    · have hm : z ∈ timeCut Ω t := ⟨mem_univ _, ⟨h.1, h.2.le⟩, mem_univ _⟩
      rw [indicator_of_mem hm, hN, if_pos h, if_pos ⟨h.1, h.2.trans_le ht.2⟩]
    · have hm : z ∉ timeCut Ω t := fun hh => h ⟨hh.2.1.1, lt_of_le_of_ne hh.2.1.2 hz⟩
      rw [indicator_of_notMem hm, if_neg h]
  have hInt : W.walshIntegral.integral (N.restrictTime t) = W.walshIntegral.integral n := by
    simpa only [one_mul, zero_mul, add_zero, one_smul, zero_smul] using
      W.walshIntegral.linear 1 0 n n (N.restrictTime t) (hVal.mono fun _ h => by simpa using h)
  have hWM := W.walshProcess_ae_eq N t
  rw [hInt] at hWM
  filter_upwards [hWeak, hWM] with ω he hω
  simpa only [hω] using he

/-- Tested Walsh martingales on a common noise have their exact
space-time cross compensator at every earlier time. This applies to
two tests of one field or to tests of distinct fields. -/
theorem PredictableL2.crossEnergy_tested_of_before {g h : PredictableL2 F}
    {a b : Ω × SpaceTime → ℝ} {H₁ H₂ : ℝ}
    (hg : ∀ z, g.val z = if 0 < z.2.1 ∧ z.2.1 < H₁ then a z else 0)
    (hh : ∀ z, h.val z = if 0 < z.2.1 ∧ z.2.1 < H₂ then b z else 0)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < H₁) (ht₂ : t < H₂) :
    g.crossEnergy h t =ᵐ[P] fun ω => ∫ r in 0..t, ∫ y, a (ω, r, y) * b (ω, r, y) := by
  refine (g.crossEnergy_ae_eq_integral_crossRate h ht).trans ?_
  apply ae_of_all
  intro ω
  change (∫ r in 0..t, g.crossRate h ω r) = ∫ r in 0..t, ∫ y, a (ω, r, y) * b (ω, r, y)
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  unfold PredictableL2.crossRate
  have h₁ : 0 < r ∧ r < H₁ := ⟨hr.1, hr.2.trans_lt ht₁⟩
  have h₂ : 0 < r ∧ r < H₂ := ⟨hr.1, hr.2.trans_lt ht₂⟩
  simp only [hg, hh, if_pos h₁, if_pos h₂]

end SBM
