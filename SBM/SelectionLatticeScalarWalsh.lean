import SBM.SelectionLatticeNegativePartBracket
import SBM.SelectionContinuousOptionalSampling

namespace SBM.SelectionLatticeCoordinate

open MeasureTheory Set Filter
open SBM.SelectionLatticeDuhamel SBM.SelectionWalshGapComparison

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- The time-zero energy convention agrees pointwise with the time-cell
square compensator. -/
theorem crossEnergy_eq_crossCell_zero (g : PredictableL2 F) (t : ℝ) (ω : Ω) :
    g.crossEnergy g t ω = crossCell g g 0 t ω := by
  rw [PredictableL2.crossEnergy, crossCell, ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have he : (ω, z) ∈ timeCut Ω t ↔ z ∈ Ioc 0 t ×ˢ (univ : Set ℝ) := by
    simp [timeCut]
  change (timeCut Ω t).indicator g.val (ω, z) * (timeCut Ω t).indicator g.val (ω, z) =
    (Ioc 0 t ×ˢ (univ : Set ℝ)).indicator (fun z => g.val (ω, z) * g.val (ω, z)) z
  by_cases hz : z ∈ Ioc 0 t ×ˢ (univ : Set ℝ)
  · simp [hz, he.mpr hz]
  · have hnot : (ω, z) ∉ timeCut Ω t := fun H => hz (he.mp H)
    simp [hz, hnot]

omit [IsProbabilityMeasure P] in
theorem crossEnergy_nonpos (g : PredictableL2 F) {t : ℝ} (ht : t ≤ 0) (ω : Ω) :
    g.crossEnergy g t ω = 0 := by
  rw [crossEnergy_eq_crossCell_zero, crossCell, Ioc_eq_empty (not_lt_of_ge ht), empty_prod,
    Measure.restrict_empty, integral_zero_measure]

theorem walshProcess_nonpos_ae_zero (W : WhiteNoise F) (g : PredictableL2 F)
    {t : ℝ} (ht : t ≤ 0) : W.walshProcess g t =ᵐ[P] 0 := by
  have hv : (g.restrictTime t).val = 0 := by
    funext z
    change (timeCut Ω t).indicator g.val z = 0
    exact indicator_of_notMem (fun hz => (not_lt_of_ge (hz.2.1.2.trans ht)) hz.2.1.1) _
  have hzero : W.walshIntegral.integral (g.restrictTime t) = 0 := by
    apply norm_eq_zero.mp
    rw [W.walshIntegral.isometry, Lp.norm_toLp, hv, eLpNorm_zero, ENNReal.toReal_zero]
  refine (W.walshProcess_ae_eq g t).trans ?_
  rw [hzero]
  exact Lp.coeFn_zero ℝ 2 P

/-- Extend the stopped-compensation interface to all real times for Walsh
cross energies. Negative times contribute zero. -/
theorem walshCrossCompensated_real_martingale (W : WhiteNoise F) (g h : PredictableL2 F) :
    Martingale (W.crossCompensated g h) F.filtration P := by
  have hm (r : ℝ) : StronglyMeasurable[F.filtration r] (W.crossCompensated g h r) :=
    (((W.walshProcess_martingale g).stronglyMeasurable r).mul
      ((W.walshProcess_martingale h).stronglyMeasurable r)).sub
      (g.measurable_crossEnergy h r).stronglyMeasurable
  have hz (r : ℝ) (hr : r ≤ 0) : W.crossCompensated g h r =ᵐ[P] 0 := by
    filter_upwards [walshProcess_nonpos_ae_zero W g hr] with ω hw
    change W.walshProcess g r ω = 0 at hw
    have he : g.crossEnergy h r ω = 0 := by
      unfold PredictableL2.crossEnergy
      convert (integral_zero SpaceTime ℝ : ∫ _ : SpaceTime, (0 : ℝ) ∂intensity = 0) using 1
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        have hcut : (ω, z) ∉ timeCut Ω r := fun hz => (not_lt_of_ge (hz.2.1.2.trans hr)) hz.2.1.1
        change (timeCut Ω r).indicator g.val (ω, z) * (h.restrictTime r).val (ω, z) = 0
        rw [indicator_of_notMem hcut, zero_mul]
    simp [WhiteNoise.crossCompensated, hw, he]
  refine ⟨hm, fun s t hst => ?_⟩
  by_cases hs : 0 ≤ s
  · exact W.condExp_crossCompensated g h hs hst
  · rcases le_total t 0 with ht | ht
    · exact (condExp_congr_ae (hz t ht)).trans (by rw [condExp_zero]; exact (hz s (le_of_not_ge hs)).symm)
    · have H := condExp_condExp_of_le (μ := P) (F.filtration.mono (le_of_not_ge hs)) (F.filtration.le 0)
        (f := W.crossCompensated g h t)
      exact H.symm.trans ((condExp_congr_ae (W.condExp_crossCompensated g h le_rfl ht)).trans
        ((condExp_congr_ae (hz 0 le_rfl)).trans (by rw [condExp_zero]; exact (hz s (le_of_not_ge hs)).symm)))

/-- The real-time square compensation is the diagonal case. -/
theorem walshSquareCompensated_martingale (W : WhiteNoise F) (g : PredictableL2 F) :
    Martingale (W.crossCompensated g g) F.filtration P :=
  walshCrossCompensated_real_martingale W g g

omit [IsProbabilityMeasure P] in
/-- The site coefficient computed from a continuous coordinate version
gives the physical bracket primitive of the actual predictable input. -/
theorem crossEnergy_localRow_sq {h T t : ℝ} (hh : 0 < h) (ht : t ≤ T)
    (i : ℤ) (g : PredictableL2 F) (c : ℝ → Ω → ℝ)
    (hg : g.val =ᵐ[noiseProductMeasure P] fun z => localRow h T i z.2 * c z.2.1 z.1) :
    g.crossEnergy g t =ᵐ[P] fun ω => ∫ r in Ioc 0 t, (normalizeCellCoeff h (c r ω)) ^ 2 := by
  have H := crossCell_localRow_sq hh le_rfl ht i g c hg
  exact H.mono fun ω hω => (crossEnergy_eq_crossCell_zero g t ω).trans hω

omit [IsProbabilityMeasure P] in
private theorem martingale_of_ae_eq_real {G : Filtration ℝ (inferInstance : MeasurableSpace Ω)}
    {X Y : ℝ → Ω → ℝ} (hX : Martingale X G P) (hY : Adapted G Y)
    (hXY : ∀ t, X t =ᵐ[P] Y t) : Martingale Y G P := by
  refine ⟨hY, fun s t hst => ?_⟩
  exact (condExp_congr_ae (hXY t).symm).trans ((hX.2 s t hst).trans (hXY s))

/-- Jointly choose continuous versions of a Walsh martingale and its square
bracket. The versions vanish at zero on every path. -/
theorem exists_continuous_walsh_and_square (W : WhiteNoise F) (g : PredictableL2 F) :
    ∃ M A : ℝ → Ω → ℝ,
      Martingale M F.filtration P ∧
      Martingale (fun t ω => M t ω ^ 2 - A t ω) F.filtration P ∧
      (∀ ω, Continuous (fun t => M t ω)) ∧ (∀ ω, Continuous (fun t => A t ω)) ∧
      (∀ ω, M 0 ω = 0 ∧ A 0 ω = 0) ∧
      (∀ t, M t =ᵐ[P] W.walshProcess g t) ∧
      (∀ t, A t =ᵐ[P] g.crossEnergy g t) := by
  classical
  obtain ⟨Z, _, hZ, hZc⟩ := W.exists_continuous_walshProcess g
  have h0 : ∀ᵐ ω ∂P, Z 0 ω = 0 := (hZ 0).trans (walshProcess_nonpos_ae_zero W g le_rfl)
  have hgood : ∀ᵐ ω ∂P, Z 0 ω = 0 ∧ Continuous (fun t => g.crossEnergy g t ω) :=
    h0.and (g.continuous_crossEnergy_ae g)
  let G := {ω | Z 0 ω = 0 ∧ Continuous (fun t => g.crossEnergy g t ω)}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := hgood
  let M (t : ℝ) (ω : Ω) := if ω ∈ G then Z (max t 0) ω else 0
  let A (t : ℝ) (ω : Ω) := if ω ∈ G then g.crossEnergy g t ω else 0
  have hMe (t : ℝ) : M t =ᵐ[P] W.walshProcess g t := by
    rcases le_total 0 t with ht | ht
    · filter_upwards [hG, hZ t] with ω hg hz
      simpa only [M, if_pos hg, max_eq_left ht] using hz
    · filter_upwards [hG, walshProcess_nonpos_ae_zero W g ht] with ω hg hz
      change Z 0 ω = 0 ∧ Continuous (fun t => g.crossEnergy g t ω) at hg
      simp only [M, if_pos (show ω ∈ G from hg), max_eq_right ht, hg.1, hz, Pi.zero_apply]
  have hAe (t : ℝ) : A t =ᵐ[P] g.crossEnergy g t :=
    hG.mono fun ω hg => if_pos hg
  have hMm : Adapted F.filtration M := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact (F.measurable_of_ae_eq ht ((W.walshProcess_martingale g).stronglyMeasurable t).measurable
        (hMe t).symm).stronglyMeasurable
    · have H : M t = 0 := by
        ext ω
        by_cases hg : ω ∈ G
        · simp only [M, if_pos hg, max_eq_right ht, hg.1, Pi.zero_apply]
        · simp only [M, if_neg hg, Pi.zero_apply]
      rw [H]
      exact stronglyMeasurable_const
  have hAm : Adapted F.filtration A := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact (F.measurable_of_ae_eq ht (g.measurable_crossEnergy g t) (hAe t).symm).stronglyMeasurable
    · have H : A t = 0 := by
        ext ω
        simp [A, crossEnergy_nonpos g ht]
      rw [H]
      exact stronglyMeasurable_const
  have hCA : Adapted F.filtration (fun t ω => M t ω ^ 2 - A t ω) :=
    fun t => ((hMm t).pow 2).sub (hAm t)
  have hCE (t : ℝ) : W.crossCompensated g g t =ᵐ[P] fun ω => M t ω ^ 2 - A t ω := by
    filter_upwards [hMe t, hAe t] with ω h₁ h₂
    simp only [WhiteNoise.crossCompensated, h₁, h₂, pow_two]
  refine ⟨M, A, martingale_of_ae_eq_real (W.walshProcess_martingale g) hMm (fun t => (hMe t).symm),
    martingale_of_ae_eq_real (walshSquareCompensated_martingale W g) hCA hCE, ?_, ?_, ?_, hMe, hAe⟩
  · intro ω
    by_cases hg : ω ∈ G
    · simpa only [M, if_pos hg] using (hZc ω).comp (continuous_id.max continuous_const)
    · simp only [M, if_neg hg, continuous_const]
  · intro ω
    by_cases hg : ω ∈ G
    · simpa only [A, if_pos hg] using hg.2
    · simp only [A, if_neg hg, continuous_const]
  · intro ω
    by_cases hg : ω ∈ G
    · simp only [M, A, if_pos hg, max_self, hg.1, crossEnergy_nonpos g le_rfl ω, and_self]
    · simp only [M, A, if_neg hg, and_self]

end SBM.SelectionLatticeCoordinate
