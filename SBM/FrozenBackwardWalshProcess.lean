import SBM.RegularizedReplayResponseProcess

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Backward test integrands on a frozen slab are all restrictions of
the terminal integrand. Strict and closed right cutoffs agree in Walsh L². -/
theorem WhiteNoise.walshProcess_of_frozen_backward (W : WhiteNoise F)
    {a t T : ℝ} (ha : 0 < a) (ht : t ≤ T) (K k : PredictableL2 F) (c : Ω × SpaceTime → ℝ)
    (hK : ∀ z, K.val z = if a ≤ z.2.1 ∧ z.2.1 < T then c z else 0)
    (hk : ∀ z, k.val z = if a ≤ z.2.1 ∧ z.2.1 < t then c z else 0) :
    W.walshProcess K t =ᵐ[P] (W.walshIntegral.integral k : Ω → ℝ) := by
  let c' (z : Ω × SpaceTime) := if a ≤ z.2.1 then c z else 0
  apply W.walshProcess_of_fixed_test ht c'
  · intro z
    rw [hK]
    by_cases hz : a ≤ z.2.1
    · simp [c', hz, ha.trans_le hz]
    · by_cases ht' : 0 < z.2.1 ∧ z.2.1 < T <;> simp [c', hz, ht']
  · intro z
    rw [hk]
    by_cases hz : a ≤ z.2.1
    · simp [c', hz, ha.trans_le hz]
    · by_cases ht' : 0 < z.2.1 ∧ z.2.1 < t <;> simp [c', hz, ht']

/-- The mixed compensator of two frozen backward tests has the spatial
cross rate of their actual coefficients. -/
theorem PredictableL2.crossEnergy_frozen_backward
    (K L : PredictableL2 F) {a t T : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ T)
    (g h : Ω × SpaceTime → ℝ)
    (hK : ∀ z, K.val z = if a ≤ z.2.1 ∧ z.2.1 < T then g z else 0)
    (hL : ∀ z, L.val z = if a ≤ z.2.1 ∧ z.2.1 < T then h z else 0) :
    K.crossEnergy L t =ᵐ[P] fun ω => ∫ s in a..t, ∫ x, g (ω, s, x) * h (ω, s, x) := by
  refine (K.crossEnergy_ae_eq_integral_crossRate L (ha.le.trans hat)).trans ?_
  apply ae_of_all
  intro ω
  let R (s : ℝ) := ∫ x, g (ω, s, x) * h (ω, s, x)
  change (∫ s in 0..t, K.crossRate L ω s) = ∫ s in a..t, R s
  rw [intervalIntegral.integral_of_le (ha.le.trans hat), intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hCut : (∫ s in Ioo (0 : ℝ) t, K.crossRate L ω s) =
      ∫ s in Ioo (0 : ℝ) t, (Ici a).indicator R s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) t) measurableSet_Ioo] with s hs
    by_cases hsa : a ≤ s
    · rw [indicator_of_mem (show s ∈ Ici a from hsa)]
      unfold PredictableL2.crossRate R
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change K.val (ω, s, x) * L.val (ω, s, x) = g (ω, s, x) * h (ω, s, x)
        rw [hK, hL, if_pos ⟨hsa, hs.2.trans_le ht⟩, if_pos ⟨hsa, hs.2.trans_le ht⟩]
    · rw [indicator_of_notMem (show s ∉ Ici a from hsa)]
      have hZero (x : ℝ) : K.val (ω, s, x) = 0 := by rw [hK, if_neg (fun h' => hsa h'.1)]
      simp [PredictableL2.crossRate, hZero]
  rw [hCut, setIntegral_indicator measurableSet_Ici]
  have hSet : Ioo (0 : ℝ) t ∩ Ici a = Ico a t := by
    ext s
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.trans_le h.1, h.2⟩, h.1⟩⟩
  rw [hSet, integral_Ico_eq_integral_Ioo]

end SBM
