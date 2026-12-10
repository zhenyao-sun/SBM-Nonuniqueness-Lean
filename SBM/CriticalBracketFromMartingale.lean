import SBM.CriticalGapEntropyBracket

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The unit-slab entropy bound from a mean-one normalized gap
martingale and the exact entropy test of its weighted pairing. -/
theorem critical_bracket_entropy_of_martingale
    (F : Filtration ℝ mΩ) (p M b α : ℝ → Ω → ℝ)
    (hp : Measurable (uncurry p)) (hMm : Measurable (uncurry M)) (hα : Measurable (uncurry α))
    (hM : Martingale M F P) (hM₀ : M 0 =ᵐ[P] fun _ => 1)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hOrder : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ ω ∂P, 0 ≤ p t ω ∧ p t ω ≤ M t ω)
    (hbI : Integrable (uncurry b) ((volume.restrict (Ioc (0 : ℝ) 1)).prod P))
    (hαI : Integrable (uncurry α) ((volume.restrict (Ioc (0 : ℝ) 1)).prod P))
    (hRates : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod P,
      0 ≤ α z.1 z.2 ∧ |b z.1 z.2| ≤ C * Real.sqrt (p z.1 z.2 * M z.1 z.2))
    (hIt : ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
      (∫ ω, criticalEntropyTest ν (Real.exp K) (p 1 ω) ∂P) =
      (∫ ω, criticalEntropyTest ν (Real.exp K) (p 0 ω) ∂P) +
      ∫ s in Ioc (0 : ℝ) 1, ∫ ω, criticalEntropySlope ν (Real.exp K) (p s ω) * b s ω +
        criticalEntropyCurvature ν (Real.exp K) (p s ω) * α s ω / 2 ∂P) :
    let B := ∫ ω, M 1 ω * min K (Real.log (max 1 (M 1 ω))) ∂P
    (∫⁻ w, ENNReal.ofReal (if 0 < p w.1 w.2 ∧ p w.1 w.2 < Real.exp K then α w.1 w.2 / p w.1 w.2 else 0)
        ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod P) ≤ ENNReal.ofReal (2 * (4 + B + C * (10 + B))) ∧
    0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ ω, M t ω * min K (Real.log (max 1 (M t ω))) ∂P) ≤ B + 4 := by
  intro B
  let G (x : ℝ) := x * min K (Real.log (max 1 x))
  have hGc : Continuous G := continuous_id.mul (continuous_const.min
    ((continuous_const.max continuous_id).log (fun x => (zero_lt_one.trans_le (le_max_left _ _)).ne')))
  have hMean (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ ω, M t ω ∂P) = 1 := by
    rw [← integral_condExp (F.le 0), integral_congr_ae (hM.condExp_ae_eq ht.1), integral_congr_ae hM₀]
    simp
  have hClipI (t : ℝ) : Integrable (fun ω => G (M t ω)) P :=
    ((hM.integrable t).norm.const_mul K).mono'
      (hGc.comp_aestronglyMeasurable (hM.integrable t).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        unfold G
        rw [norm_mul, Real.norm_of_nonneg (le_min hK (Real.log_nonneg (le_max_left _ _))), mul_comm K]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _))
  have hEnd : 1 ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hPos : 0 ≤ᵐ[P] M 1 := (hOrder 1 hEnd).mono fun _ h => h.1.trans h.2
  have hClip (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ ω, G (M t ω) ∂P) ≤ B + 4 := by
    have h := clippedLogMoment_condExp_le (F.le t) hK (hM.integrable 1) hPos (hMean 1 hEnd)
    have he := (hM.condExp_ae_eq ht.2).mono fun _ he => congrArg G he
    exact (integral_congr_ae he).ge.trans h
  have hB : 0 ≤ B := integral_nonneg_of_ae (hPos.mono fun ω h => mul_nonneg h
    (le_min hK (Real.log_nonneg (le_max_left _ _))))
  have hpI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Integrable (p t) P :=
    (hM.integrable t).mono' (hp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((hOrder t ht).mono fun ω h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hOrd : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod P,
      0 ≤ p z.1 z.2 ∧ p z.1 z.2 ≤ M z.1 z.2 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const hp).inter
      (measurableSet_le hp hMm))).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with t ht
    exact hOrder t (Ioc_subset_Icc_self ht)
  refine ⟨lintegral_critical_gap_bracket_le p M b α hp hα hK hC hOrd
    ((hOrder 0 ⟨le_rfl, zero_le_one⟩).mono fun _ h => h.1) (hOrder 1 hEnd) hpI
    (fun t ht => ⟨hM.integrable t, hMean t ht⟩) (fun t ht => ⟨hClipI t, hClip t ht⟩)
    le_rfl hbI hαI hRates hIt, hB, hClip⟩

end SBM
