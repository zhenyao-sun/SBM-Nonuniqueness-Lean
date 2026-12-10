import SBM.ShiftedRectangleLaw
import SBM.GaussianGridIncrements
import SBM.LikelihoodFuture
import SBM.WhiteNoiseWeightLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 800000 in
/-- A terminal likelihood and a drift supported up to that time
extend the shifted Gaussian law to every later horizon. After the
terminal time the noise has its original independent increments. -/
theorem WhiteNoise.hasShiftedSpatialLaw_after_terminal (W : WhiteNoise F)
    (k : PredictableL2 F) {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (hzero : ∀ z, T < z.2.1 → k.val z = 0)
    {L : Ω → ℝ} (hL : Measurable[F.filtration T] L) (hLi : Integrable L P)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hmean : ∫ ω, L ω ∂P = 1)
    (hG : W.HasShiftedSpatialLaw k (likelihoodMeasure P L) hT) :
    W.HasShiftedSpatialLaw k (likelihoodMeasure P L) (hT.trans hTU) := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  intro w hw hW s hs t ht hst
  let Y := W.shiftedSpatialValue k (hT.trans hTU) hw hW
  let Z := W.shiftedSpatialValue k hT hw hW
  have hY (r : ℝ) : Measurable[F.filtration r] (Y r) :=
    W.shiftedSpatialValue_measurable k (hT.trans hTU) hw hW r
  have hshort {r u : ℝ} (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ T) :
      HasLaw (Y u - Y r) (gaussianReal 0 ((∫ y, w y ^ 2) * (u - r)).toNNReal) Q ∧
        Indep ((borel ℝ).comap (Y u - Y r)) (F.filtration r) Q := by
    have hLaws := hG hw hW r ⟨hr, hru.trans hu⟩ u ⟨hr.trans hru, hu⟩ hru
    have he : (Y u - Y r) =ᵐ[Q] (Z u - Z r) :=
      ((W.shiftedWalshValue_spatialWeight_ae_eq k hr hru (hu.trans hTU) hw hW).symm.trans
        (W.shiftedWalshValue_spatialWeight_ae_eq k hr hru hu hw hW)).filter_mono hQP.ae_le
    exact ⟨hLaws.1.congr he, indep_comap_congr_ae hLaws.2 he⟩
  have hlate {r u : ℝ} (hr : T ≤ r) (hru : r ≤ u) (hu : u ≤ U) :
      HasLaw (Y u - Y r) (gaussianReal 0 ((∫ y, w y ^ 2) * (u - r)).toNNReal) Q ∧
        Indep ((borel ℝ).comap (Y u - Y r)) (F.filtration r) Q := by
    let g : PredictableL2 F := PredictableL2.ofSpatialWeight (hT.trans hr) hru hw hW
    let B := W.walshProcess (PredictableL2.ofSpatialWeight le_rfl (hT.trans hTU) hw hW) u -
      W.walshProcess (PredictableL2.ofSpatialWeight le_rfl (hT.trans hTU) hw hW) r
    have hB : Measurable B := by
      exact ((W.walshProcess_martingale _).1 u).measurable.mono
        (F.filtration.le _) le_rfl |>.sub
        (((W.walshProcess_martingale _).1 r).measurable.mono (F.filtration.le _) le_rfl)
    have hBe : B =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ) := by
      simpa only [B, g] using
        W.walshProcess_spatialWeight_increment le_rfl (hT.trans hr) hru hu hw hW
    have hLaw := W.spatialWeight_law_indep (hT.trans hr) hru hw hW
    have hBQ := law_indep_likelihood_of_past (F.filtration.le r)
      (hL.mono (F.filtration.mono hr) le_rfl) hLi hL₀ hmean hB
      (indep_comap_congr_ae hLaw.2 hBe)
    have hK : W.shiftedWalshValue k g =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ) := by
      apply ae_of_all
      intro ω
      unfold WhiteNoise.shiftedWalshValue
      have hi : (∫ p, k.val (ω, p) * g.val (ω, p) ∂intensity) = 0 := by
        rw [← integral_zero (α := SpaceTime) (μ := intensity) (G := ℝ)]
        apply integral_congr_ae
        apply ae_of_all
        intro p
        change k.val (ω, p) * spatialWeightIntegrand w r u p = 0
        by_cases hp : p.1 ∈ Ioc r u
        · rw [hzero (ω, p) (hr.trans_lt hp.1), zero_mul]
        · rw [spatialWeightIntegrand, indicator_of_notMem hp, mul_zero]
      rw [hi, sub_zero]
    have hYB : (Y u - Y r) =ᵐ[Q] B :=
      (((W.shiftedWalshValue_spatialWeight_ae_eq k (hT.trans hr) hru hu hw hW).symm.trans hK).trans
        hBe.symm).filter_mono hQP.ae_le
    have hmap := (hLaw.1.congr hBe).map_eq
    exact ⟨⟨(hBQ.1.congr hYB).aemeasurable,
      (hBQ.1.congr hYB).map_eq.trans (by simpa only [mul_comm] using hmap)⟩,
      indep_comap_congr_ae hBQ.2 hYB⟩
  by_cases ht₀ : t ≤ T
  · exact hshort hs.1 hst ht₀
  · by_cases hs₀ : T ≤ s
    · exact hlate hs₀ hst ht.2
    · have hsr := (lt_of_not_ge hs₀).le
      have hrt := (lt_of_not_ge ht₀).le
      have h₁ := hshort hs.1 hsr le_rfl
      have h₂ := hlate le_rfl hrt ht.2
      exact gaussianIncrement_law_indep_append F.filtration hsr hrt
        (integral_nonneg fun _ => sq_nonneg _) Y hY h₁.1 h₁.2 h₂.1 h₂.2

end SBM
