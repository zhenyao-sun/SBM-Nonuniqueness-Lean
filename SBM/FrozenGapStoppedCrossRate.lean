import SBM.FrozenGapBoundedCompensation
import SBM.Coefficient

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
set_option maxHeartbeats 1250000 in
/-- The stopped lower field's mixed bracket costs at most half the
supremum of a signed test weight after dividing by the normalized gap. -/
theorem stopped_gap_crossRate_bounds
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a)
    (u v : Field Ω) (k g : PredictableL2 F)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (u p.1 p.2.1 p.2.2) - regularizedCoeff η (v p.1 p.2.1 p.2.2))))
    (w : Ω × SpaceTime → ℝ) (C : ℝ → ℝ) (hCm : Measurable C) (hC : ∀ q, 0 ≤ C q)
    (hw : ∀ z, |w z| ≤ C z.2.1)
    (hg : g.val = fun p => w p * regularizedCoeff η (v p.1 p.2.1 p.2.2))
    (hOrder : ∀ q ∈ Ioc a T, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω q x ∧ v ω q x ≤ u ω q x)
    (hSpatial : ∀ q ∈ Ioc a T, ∀ᵐ ω ∂P, Integrable (fun x => u ω q x - v ω q x))
    {d : Ω → ℝ} (hd : Measurable d) (hd₀ : ∀ ω, 0 ≤ d ω)
    {D : ℝ → Ω → ℝ} (hDm : Measurable (fun z : Ω × ℝ =>
      if z.2 ≤ T then D z.2 z.1 else 0))
    (hDi : Integrable (D T) P) (hD₀ : ∀ ω, 0 ≤ D T ω) (hMean : (∫ ω, D T ω ∂P) = 1)
    (hDgap : ∀ q ∈ Ioc a T, ∀ᵐ ω ∂P, d ω ≠ 0 → D q ω = d ω * ∫ x, u ω q x - v ω q x)
    (τ : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hCut : ∀ ω q, q ∈ Icc a (τ ω) → δ ≤ D q ω)
    (hwStop : ∀ ω q x, τ ω < q → w (ω, q, x) = 0) :
    let Q := likelihoodMeasure P (D T)
    (∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)),
      d z.1 * k.crossRate g z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1) ∧
    (∀ᵐ z ∂Q.prod (volume.restrict (Ioc a T)),
      |d z.1 * k.crossRate g z.1 z.2 / D z.2 z.1| ≤ C z.2 / 2) := by
  intro Q
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hDi (ae_of_all _ hD₀) hMean
  let ν : Measure ℝ := volume.restrict (Ioc a T)
  let γ : Ω × ℝ → ℝ := fun z => d z.1 * k.crossRate g z.1 z.2
  let D' : Ω × ℝ → ℝ := fun z => if z.2 ≤ T then D z.2 z.1 else 0
  have hγ : Measurable γ := (hd.comp measurable_fst).mul (k.measurable_crossRate g)
  have hν : ∀ᵐ q ∂ν, q ∈ Ioc a T := ae_restrict_mem measurableSet_Ioc
  have hTime : ∀ᵐ z ∂P.prod ν, z.2 ∈ Ioc a T :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (ae_of_all _ fun _ => hν)
  have h0 (ω : Ω) (q : ℝ) (hq : τ ω < q) : γ (ω, q) = 0 := by
    have hz (x : ℝ) : g.val (ω, q, x) = 0 := by
      rw [hg]
      dsimp only
      rw [hwStop ω q x hq, zero_mul]
    simp [γ, PredictableL2.crossRate, hz]
  constructor
  · filter_upwards [hTime] with z hz
    intro hne
    exact hCut z.1 z.2 ⟨hz.1.le, le_of_not_gt fun he => hne (h0 z.1 z.2 he)⟩
  · have hAc : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hb (q : ℝ) (hq : q ∈ Ioc a T) :
        ∀ᵐ ω ∂Q, |γ (ω, q) / D' (ω, q)| ≤ C q / 2 := by
      apply hAc.ae_le
      filter_upwards [hOrder q hq, hSpatial q hq, hDgap q hq] with ω ho hi hgap
      rw [show D' (ω, q) = D q ω by simp [D', hq.2]]
      by_cases hdw : d ω = 0
      · simpa [γ, hdw] using (div_nonneg (hC q) (by norm_num) : 0 ≤ C q / 2)
      by_cases hτ : q ≤ τ ω
      · have hDpos := hδ.trans_le (hCut ω q ⟨hq.1.le, hτ⟩)
        have hPoint (x : ℝ) : |k.val (ω, q, x) * g.val (ω, q, x)| ≤
            C q * ((u ω q x - v ω q x) / 2) := by
          have hqa : (ω, q, x) ∉ timeCut Ω a := fun h => hq.1.not_ge h.2.1.2
          have hqt : (ω, q, x) ∈ timeCut Ω T := ⟨mem_univ _, ⟨ha.trans_lt hq.1, hq.2⟩, mem_univ _⟩
          have hDelta : 0 ≤ regularizedCoeff η (u ω q x) - regularizedCoeff η (v ω q x) := by
            apply sub_nonneg.mpr
            unfold regularizedCoeff
            exact sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add_right (max_le_max (ho x).2 le_rfl) η)) _
          have hv₀ := regularizedCoeff_nonneg η (v ω q x)
          rw [hk, hg, indicator_of_mem (mem_compl hqa), indicator_of_mem hqt]
          change |(regularizedCoeff η (u ω q x) - regularizedCoeff η (v ω q x)) *
            (w (ω, q, x) * regularizedCoeff η (v ω q x))| ≤ _
          rw [show (regularizedCoeff η (u ω q x) - regularizedCoeff η (v ω q x)) *
            (w (ω, q, x) * regularizedCoeff η (v ω q x)) =
            w (ω, q, x) * (regularizedCoeff η (v ω q x) *
              (regularizedCoeff η (u ω q x) - regularizedCoeff η (v ω q x))) by ring,
            abs_mul, abs_of_nonneg (mul_nonneg hv₀ hDelta)]
          exact (mul_le_mul_of_nonneg_right (hw _) (mul_nonneg hv₀ hDelta)).trans
            (mul_le_mul_of_nonneg_left (regularizedCoeff_mixed_le hη (ho x).1 (ho x).2) (hC q))
        have hBoundI := (hi.div_const 2).const_mul (C q)
        have hMeas := ((k.predictable.mul g.predictable).mono F.predictable_le le_rfl).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
            Measurable (fun x : ℝ => (ω, q, x)))
        have hI : Integrable (fun x => k.val (ω, q, x) * g.val (ω, q, x)) :=
          hBoundI.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun x => by
            simpa only [Real.norm_eq_abs] using hPoint x)
        have hCross : |k.crossRate g ω q| ≤ C q * ((∫ x, u ω q x - v ω q x) / 2) := by
          unfold PredictableL2.crossRate
          rw [← integral_div, ← integral_const_mul]
          exact abs_integral_le_integral_abs.trans (integral_mono hI.abs hBoundI hPoint)
        rw [abs_div, abs_of_nonneg hDpos.le]
        apply (div_le_iff₀ hDpos).mpr
        change |d ω * k.crossRate g ω q| ≤ _
        rw [abs_mul, abs_of_nonneg (hd₀ ω), hgap hdw]
        exact (mul_le_mul_of_nonneg_left hCross (hd₀ ω)).trans_eq (by ring)
      · rw [h0 ω q (lt_of_not_ge hτ), zero_div, abs_zero]
        exact div_nonneg (hC q) (by norm_num)
    have hm : MeasurableSet {z : Ω × ℝ | |γ z / D' z| ≤ C z.2 / 2} :=
      measurableSet_le (hγ.div hDm).abs ((hCm.comp measurable_snd).div_const 2)
    have he : ∀ᵐ z ∂Q.prod ν, |γ z / D' z| ≤ C z.2 / 2 :=
      (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 (hν.mono hb))
    have hT : ∀ᵐ z ∂Q.prod ν, z.2 ∈ Ioc a T :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (ae_of_all _ fun _ => hν)
    filter_upwards [he, hT] with z hz ht
    simpa only [γ, D', if_pos ht.2] using hz

end SBM
