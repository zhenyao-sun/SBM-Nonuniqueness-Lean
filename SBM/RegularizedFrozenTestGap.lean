import SBM.StoppedReplayTestIdentity
import SBM.FrozenWalshIncrement

open MeasureTheory Set Filter Function

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- After a common forcing cutoff, the tested gap of the actual pair is
the random initial tested gap plus the heat generator and one Walsh process.
The same post-cut integrand works at every deterministic observation time. -/
theorem PrescribedRegularizedMildOn.exists_frozen_test_gap
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hSrcB : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hSrcC : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => c ω p.1 p.2) intensity)
    (hFreezeB : ∀ ω r x, a < r → b ω r x = 0)
    (hFreezeC : ∀ ω r x, a < r → c ω r x = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ))) {B C E : ℝ}
    (hB : ∀ x, |φ x| ≤ B) (hC : ∀ x, |deriv φ x| ≤ C)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) :
    ∃ N : PredictableL2 F,
      (∀ z, N.val z = if a < z.2.1 ∧ z.2.1 < T then
        φ z.2.2 * (regularizedCoeff η (u z.1 z.2.1 z.2.2) -
          regularizedCoeff η (v z.1 z.2.1 z.2.2)) else 0) ∧
      Martingale (W.walshProcess N) F.filtration P ∧
      ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, (∫ x, φ x * (u ω t x - v ω t x)) =
        (∫ x, φ x * (u ω a x - v ω a x)) + W.walshProcess N t ω +
        (1 / 2) * (∫ s in a..t, ∫ x, deriv (deriv φ) x * (u ω s x - v ω s x)) := by
  have hT : 0 < T := ha.trans_le haT
  obtain ⟨N₀, hN₀, _, hEq⟩ := U.exists_testedWeakDifferenceProcess hη hT hf hfI hBf
    V hb hc hSrcB hSrcC hφ hφ₁ hφ₂ hΔ hB hC hE
  let N := N₀.afterTime a
  refine ⟨N, ?_, W.walshProcess_martingale N, fun t ht => ?_⟩
  · intro z
    change (timeCut Ω a)ᶜ.indicator N₀.val z = _
    simp only [indicator, hN₀]
    by_cases hz₀ : 0 < z.2.1
    · by_cases hz : a < z.2.1
      · have hc' : z ∉ timeCut Ω a := fun h => hz.not_ge h.2.1.2
        simp [hz, hz₀, hc']
      · have hc' : z ∈ timeCut Ω a := ⟨mem_univ _, ⟨hz₀, le_of_not_gt hz⟩, mem_univ _⟩
        simp [hz, hc']
    · have hz : ¬a < z.2.1 := fun h => hz₀ (ha.trans h)
      by_cases hc' : z ∈ timeCut Ω a <;> simp [hz₀, hz, hc']
  · let ψ := deriv (deriv φ)
    have hψ : Measurable ψ := (contDiff_one_iff_deriv.mp
      (contDiff_succ_iff_deriv.mp hφ).2.2).2.measurable
    have hU := (U.test_integrable (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩) hψ hΔ).2
    have hV := (V.test_integrable (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩) hψ hΔ).2
    filter_upwards [hEq a ⟨ha, haT⟩, hEq t ⟨ha.trans_le ht.1, ht.2⟩,
      W.walshProcess_afterTime N₀ ht.1, hU, hV] with ω hEa hEt hW hUi hVi
    have hGen : IntervalIntegrable (fun s => ∫ x, ψ x * (u ω s x - v ω s x)) volume 0 T := by
      refine (hUi.2.sub hVi.2).congr_ae ?_
      rw [uIoc_of_le hT.le]
      filter_upwards [hUi.1, hVi.1] with s hu hv
      simp only [mul_sub, integral_sub hu hv]
    have hSub := intervalIntegral.integral_add_adjacent_intervals
      (hGen.mono_set (uIcc_subset_uIcc
        (left_mem_uIcc (a := (0 : ℝ)) (b := T)) (show a ∈ uIcc 0 T from by
          rw [uIcc_of_le hT.le]; exact ⟨ha.le, haT⟩)))
      (hGen.mono_set (uIcc_subset_uIcc
        (show a ∈ uIcc 0 T from by rw [uIcc_of_le hT.le]; exact ⟨ha.le, haT⟩)
        (show t ∈ uIcc 0 T from by rw [uIcc_of_le hT.le]; exact ⟨ha.le.trans ht.1, ht.2⟩)))
    have hSrc :
        (∫ p : SpaceTime, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) *
          (b ω p.1 p.2 - c ω p.1 p.2) ∂intensity) =
        ∫ p : SpaceTime, (if 0 < p.1 ∧ p.1 < a then φ p.2 else 0) *
          (b ω p.1 p.2 - c ω p.1 p.2) ∂intensity := by
      apply integral_congr_ae
      filter_upwards [ae_time_ne a] with p hp
      by_cases hpa : p.1 < a
      · have hpt : p.1 < t := hpa.trans_le ht.1
        simp [hpa, hpt]
      · have hap : a < p.1 := lt_of_le_of_ne (le_of_not_gt hpa) (Ne.symm hp)
        simp [hFreezeB ω p.1 p.2 hap, hFreezeC ω p.1 p.2 hap]
    change W.walshProcess N t ω = W.walshProcess N₀ t ω - W.walshProcess N₀ a ω at hW
    rw [hEt, hEa, hW, hSrc]
    change _ = _ + _ + (1 / 2) * (∫ s in a..t, ∫ x, ψ x * (u ω s x - v ω s x))
    rw [← hSub]
    ring

/-- The post-cut Walsh test has the exact spatial bracket density.
The endpoint convention for the cutoff has no contribution to the bracket. -/
theorem PredictableL2.crossEnergy_frozen_test_gap
    (N : PredictableL2 F) {a t T η : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    (u v : Field Ω) (φ : ℝ → ℝ)
    (hN : ∀ z, N.val z = if a < z.2.1 ∧ z.2.1 < T then
        φ z.2.2 * (regularizedCoeff η (u z.1 z.2.1 z.2.2) -
          regularizedCoeff η (v z.1 z.2.1 z.2.2)) else 0) :
    N.crossEnergy N t =ᵐ[P] fun ω => ∫ s in a..t, ∫ x,
      φ x ^ 2 * (regularizedCoeff η (u ω s x) - regularizedCoeff η (v ω s x)) ^ 2 := by
  refine (N.crossEnergy_ae_eq_integral_crossRate N (ha.trans hat)).trans ?_
  apply ae_of_all
  intro ω
  let R (s : ℝ) := ∫ x, φ x ^ 2 *
    (regularizedCoeff η (u ω s x) - regularizedCoeff η (v ω s x)) ^ 2
  change (∫ r in 0..t, N.crossRate N ω r) = ∫ s in a..t, R s
  rw [intervalIntegral.integral_of_le (ha.trans hat), intervalIntegral.integral_of_le hat]
  have hCut : (∫ s in Ioc (0 : ℝ) t, N.crossRate N ω s) =
      ∫ s in Ioc (0 : ℝ) t, (Ioi a).indicator R s := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) t) measurableSet_Ioo] with s hs
    by_cases h : a < s
    · rw [indicator_of_mem (show s ∈ Ioi a from h)]
      unfold PredictableL2.crossRate R
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change N.val (ω, s, x) * N.val (ω, s, x) =
          φ x ^ 2 * (regularizedCoeff η (u ω s x) - regularizedCoeff η (v ω s x)) ^ 2
        rw [hN, if_pos ⟨h, hs.2.trans_le htT⟩, ← pow_two, mul_pow]
    · rw [indicator_of_notMem (show s ∉ Ioi a from h)]
      have hZero : ∀ x : ℝ, N.val (ω, s, x) = 0 := fun x => by rw [hN, if_neg (fun h' => h h'.1)]
      simp [PredictableL2.crossRate, hZero]
  rw [hCut, setIntegral_indicator measurableSet_Ioi]
  have hEq : Ioc (0 : ℝ) t ∩ Ioi a = Ioc a t := by
    ext s
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [hEq]

end SBM
