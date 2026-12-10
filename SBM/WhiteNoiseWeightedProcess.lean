import SBM.WhiteNoiseSpatialWeight

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

-- The two cuts of an interval differ exactly by the intervening interval.
private theorem spatialWeight_restrictTime_sub {r s t T : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume) :
    let g : PredictableL2 F := PredictableL2.ofSpatialWeight hr (hrs.trans (hst.trans htT)) hw hL
    (PredictableL2.ofSpatialWeight (hr.trans hrs) hst hw hL : PredictableL2 F).val =
      fun z => (g.restrictTime t).val z - (g.restrictTime s).val z := by
  intro g
  ext z
  change (Ioc s t).indicator (fun _ => w z.2.2) z.2.1 =
    (timeCut Ω t).indicator g.val z - (timeCut Ω s).indicator g.val z
  by_cases hz : s < z.2.1
  · have hz₀ := (hr.trans hrs).trans_lt hz
    have hzr := hrs.trans_lt hz
    by_cases ht : z.2.1 ≤ t
    · have ht' := ht.trans htT
      simp [timeCut, Set.indicator, g, PredictableL2.ofSpatialWeight, spatialWeightIntegrand,
        hz, hz₀, hzr, ht, ht', not_le_of_gt hz]
    · have hs' : ¬ z.2.1 ≤ s := not_le_of_gt hz
      simp [timeCut, Set.indicator, hz, ht, hs']
  · have hs' := le_of_not_gt hz
    have ht' := hs'.trans hst
    by_cases hz₀ : 0 < z.2.1
    · simp [timeCut, Set.indicator, hz, hz₀, hs', ht']
    · simp [timeCut, Set.indicator, hz, hz₀]

/-- The increment of the Walsh coordinate for a fixed spatial weight
is the integral of that weight over the intervening time interval. -/
theorem WhiteNoise.walshProcess_spatialWeight_increment (W : WhiteNoise F)
    {r s t T : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume) :
    let g : PredictableL2 F := PredictableL2.ofSpatialWeight hr (hrs.trans (hst.trans htT)) hw hL
    (W.walshProcess g t - W.walshProcess g s) =ᵐ[P]
      (W.walshIntegral.integral
        (PredictableL2.ofSpatialWeight (hr.trans hrs) hst hw hL) : Ω → ℝ) := by
  intro g
  let k : PredictableL2 F := PredictableL2.ofSpatialWeight (hr.trans hrs) hst hw hL
  have hsub : W.walshIntegral.integral k =
      W.walshIntegral.integral (g.restrictTime t) - W.walshIntegral.integral (g.restrictTime s) := by
    simpa [sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) (g.restrictTime t)
      (g.restrictTime s) k (Filter.EventuallyEq.of_eq (by
        simpa [sub_eq_add_neg] using spatialWeight_restrictTime_sub (F := F) hr hrs hst htT hw hL))
  filter_upwards [W.walshProcess_ae_eq g t,
    W.walshProcess_ae_eq g s,
    Lp.coeFn_sub (W.walshIntegral.integral (g.restrictTime t))
      (W.walshIntegral.integral (g.restrictTime s))] with ω htω hsω hω
  change W.walshProcess g t ω - W.walshProcess g s ω = W.walshIntegral.integral k ω
  rw [hsub, hω, Pi.sub_apply, htω, hsω]

/-- Each deterministic spatial L² weight admits an adapted continuous
Walsh coordinate on a bounded interval, with the expected Walsh increments. -/
theorem WhiteNoise.exists_continuous_spatialWeightProcess (W : WhiteNoise F)
    {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) {w : ℝ → ℝ}
    (hw : Measurable w) (hL : MemLp w 2 volume) :
    ∃ Y : ℝ → Ω → ℝ, (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Y r =ᵐ[P] 0 ∧
      ∀ s (hs : s ∈ Icc r T), ∀ t ∈ Icc r T, ∀ hst : s ≤ t,
        (Y t - Y s) =ᵐ[P] (W.walshIntegral.integral
          (PredictableL2.ofSpatialWeight (hr.trans hs.1) hst hw hL) : Ω → ℝ) := by
  let g : PredictableL2 F := PredictableL2.ofSpatialWeight hr hrT hw hL
  obtain ⟨Y, hYm, hYeq, hYcont⟩ := W.exists_continuous_walshProcess g
  have hcut : (g.restrictTime r).val = 0 := by
    ext z
    change (timeCut Ω r).indicator g.val z = 0
    by_cases hz : z ∈ timeCut Ω r
    · have hn : ¬ r < z.2.1 := not_lt_of_ge hz.2.1.2
      simp [g, PredictableL2.ofSpatialWeight, spatialWeightIntegrand,
        Set.indicator, hn]
    · simp [Set.indicator_of_notMem hz]
  have hY₀ : Y r =ᵐ[P] 0 := by
    have h : W.walshIntegral.integral (g.restrictTime r) = 0 := by
      simpa using W.walshIntegral.linear 0 0 g g (g.restrictTime r)
        (by rw [hcut]; exact ae_of_all _ fun z => by simp)
    refine (hYeq r).trans ((W.walshProcess_ae_eq g r).trans ?_)
    rw [h]
    exact Lp.coeFn_zero ℝ 2 P
  refine ⟨Y, hYm, hYcont, hY₀, ?_⟩
  intro s hs t ht hst
  exact ((hYeq t).sub (hYeq s)).trans (W.walshProcess_spatialWeight_increment hr hs.1 hst ht.2 hw hL)

end SBM
