import SBM.RandomSourceBumpLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
open SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A compact Lipschitz unit bump centered at a start-measurable
proposal yields an adapted continuous Brownian coordinate of the same
white noise. Every increment is independent of the corresponding past. -/
theorem WhiteNoise.exists_startMeasurable_bumpBrownian (W : WhiteNoise F)
    {r T m R : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) (hm : 0 < m) (hR : 0 ≤ R)
    {X : Ω → ℝ} (hX : Measurable[F.filtration r] X)
    {w : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L w)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1) :
    let g := PredictableL2.ofStartMeasurableBump hr hrT hm hX hL.continuous.measurable hunit
    ∃ B : ℝ → Ω → ℝ,
      (∀ t ≥ 0, Measurable[F.filtration t] (B t)) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧ B r =ᵐ[P] 0 ∧
      (∀ t, B t =ᵐ[P] W.walshProcess g t) ∧
      ∀ s (hs : s ∈ Icc r T), ∀ t ∈ Icc r T, ∀ hst : s ≤ t,
        (B t - B s) =ᵐ[P] (W.walshIntegral.integral
          (PredictableL2.ofStartMeasurableBump (hr.trans hs.1) hst hm
            (hX.mono (F.filtration.mono hs.1) le_rfl) hL.continuous.measurable hunit) : Ω → ℝ) ∧
        HasLaw (B t - B s) (gaussianReal 0 (t - s).toNNReal) P ∧
        Indep ((borel ℝ).comap (B t - B s)) (F.filtration s) P := by
  intro g
  obtain ⟨B, hBm, hBe, hBc⟩ := W.exists_continuous_walshProcess g
  have hcut : (g.restrictTime r).val = 0 := by
    ext z
    change (timeCut Ω r).indicator g.val z = 0
    by_cases hz : z ∈ timeCut Ω r
    · have hn : z.2.1 ∉ Ioc r T := fun h => hz.2.1.2.not_gt h.1
      rw [indicator_of_mem hz]
      change spatialWeightIntegrand (sourceBump m (X z.1) w) r T z.2 = 0
      rw [spatialWeightIntegrand, indicator_of_notMem hn]
    · rw [indicator_of_notMem hz]
  have hB₀ : B r =ᵐ[P] 0 := by
    have h : W.walshIntegral.integral (g.restrictTime r) = 0 := by
      simpa using W.walshIntegral.linear 0 0 g g (g.restrictTime r)
        (by rw [hcut]; exact ae_of_all _ fun z => by simp)
    refine (hBe r).trans ((W.walshProcess_ae_eq g r).trans ?_)
    rw [h]
    exact Lp.coeFn_zero ℝ 2 P
  refine ⟨B, hBm, hBc, hB₀, hBe, ?_⟩
  intro s hs t ht hst
  have hX' : Measurable[F.filtration s] X := hX.mono (F.filtration.mono hs.1) le_rfl
  let k : PredictableL2 F := PredictableL2.ofStartMeasurableBump (hr.trans hs.1) hst hm
    hX' hL.continuous.measurable hunit
  have he : ∀ z, k.val z = (g.restrictTime t).val z - (g.restrictTime s).val z := by
    intro z
    change (Ioc s t).indicator (fun _ => sourceBump m (X z.1) w z.2.2) z.2.1 =
      (timeCut Ω t).indicator g.val z - (timeCut Ω s).indicator g.val z
    have hg : g.val z = spatialWeightIntegrand (sourceBump m (X z.1) w) r T z.2 := rfl
    by_cases hz : s < z.2.1
    · have hz₀ := (hr.trans hs.1).trans_lt hz
      have hzr := hs.1.trans_lt hz
      by_cases hzt : z.2.1 ≤ t
      · have ht' := hzt.trans ht.2
        simp [timeCut, Set.indicator, hg, spatialWeightIntegrand, hz, hz₀, hzr, hzt, ht',
          not_le_of_gt hz]
      · have hs' : ¬ z.2.1 ≤ s := not_le_of_gt hz
        simp [timeCut, Set.indicator, hz, hzt, hs']
    · have hs' := le_of_not_gt hz
      have ht' := hs'.trans hst
      by_cases hz₀ : 0 < z.2.1
      · simp [timeCut, Set.indicator, hz, hz₀, hs', ht']
      · simp [timeCut, Set.indicator, hz, hz₀]
  have hlin : W.walshIntegral.integral k =
      W.walshIntegral.integral (g.restrictTime t) - W.walshIntegral.integral (g.restrictTime s) := by
    simpa [sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) (g.restrictTime t)
      (g.restrictTime s) k (ae_of_all _ fun z => by simp [he z, sub_eq_add_neg])
  have hinc : B t - B s =ᵐ[P] (W.walshIntegral.integral k : Ω → ℝ) := by
    filter_upwards [hBe t, hBe s, W.walshProcess_ae_eq g t, W.walshProcess_ae_eq g s,
      Lp.coeFn_sub (W.walshIntegral.integral (g.restrictTime t))
        (W.walshIntegral.integral (g.restrictTime s))] with ω hBt hBs htω hsω hω
    change B t ω - B s ω = W.walshIntegral.integral k ω
    rw [hBt, hBs, htω, hsω, hlin, hω, Pi.sub_apply]
  have ⟨hLaw, hI⟩ := W.startMeasurableSourceBump_law_indep (hr.trans hs.1) hst hm hR
    hX' hL hw₀ hunit
  exact ⟨hinc, hLaw.congr hinc, indep_comap_of_ae_eq hI hinc⟩

end SBM
