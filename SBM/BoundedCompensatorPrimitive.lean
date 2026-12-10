import SBM.SelectionReciprocalPrimitive

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace SBM

/-- A bounded version of a predictable drift gives an adapted primitive
with a deterministic Lipschitz bound. Clipping the instantaneous rate
preserves the primitive at each fixed observation under the tilted law. -/
theorem exists_lipschitz_compensator_primitive
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (F : Filtration ℝ mΩ) {a T C : ℝ} (haT : a ≤ T) (hC : 0 ≤ C)
    (b : Ω → ℝ → ℝ)
    (hHistory : ∀ t ∈ Icc a T, Measurable[(F t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then b z.1 z.2 else 0))
    (hBound : ∀ᵐ z ∂Q.prod (volume.restrict (Ioc a T)), |b z.1 z.2| ≤ C) :
    ∃ A : ℝ → Ω → ℝ, A a = 0 ∧
      (∀ t ∈ Icc a T, StronglyMeasurable[F t] (A t)) ∧
      (∀ r ∈ Icc a T, ∀ s ∈ Icc r T, ∀ ω, |A s ω - A r ω| ≤ C * (s - r)) ∧
      (∀ t ∈ Icc a T, A t =ᵐ[Q] fun ω => ∫ r in a..t, b ω r) := by
  let c (ω : Ω) (r : ℝ) := max (-C) (min C (b ω r))
  let A (t : ℝ) (ω : Ω) := ∫ r in a..t, c ω r
  have hCabs (ω : Ω) (r : ℝ) : |c ω r| ≤ C := by
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_left _ _)⟩
  have hm (t : ℝ) (ht : t ∈ Icc a T) : Measurable[(F t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then c z.1 z.2 else 0) := by
    have hc : Measurable[(F t).prod (borel ℝ)] (fun z : Ω × ℝ =>
        max (-C) (min C (if z.2 ≤ t then b z.1 z.2 else 0))) :=
      measurable_const.max (measurable_const.min (hHistory t ht))
    convert hc using 1
    funext z
    by_cases h : z.2 ≤ t <;> simp [c, h, hC, neg_nonpos.mpr hC]
  refine ⟨A, funext (fun ω => intervalIntegral.integral_same), ?_, ?_, ?_⟩
  · intro t ht
    letI : MeasurableSpace Ω := F t
    have hi := (hm t ht).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc a t))
    convert hi using 1
    funext ω
    rw [show A t ω = ∫ r in a..t, c ω r from rfl, intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [hr.2]
  · intro r hr s hs ω
    have hf : Measurable (fun q => if q ≤ T then c ω q else 0) := by
      letI : MeasurableSpace Ω := F T
      exact (hm T ⟨haT, le_rfl⟩).comp (measurable_const.prodMk measurable_id)
    have hI (l u : ℝ) (hlu : l ≤ u) (hu : u ≤ T) : IntervalIntegrable (c ω) volume l u := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu).2
      have hi : IntegrableOn (fun q => if q ≤ T then c ω q else 0) (Ioc l u) :=
        (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun q => by
          by_cases h : q ≤ T
          · simpa only [if_pos h, Real.norm_eq_abs] using hCabs ω q
          · simp [h, hC])
      refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      simp [hq.2.trans hu]
    have he := intervalIntegral.integral_add_adjacent_intervals (hI a r hr.1 hr.2)
      (hI r s hs.1 hs.2)
    have hDiff : A s ω - A r ω = ∫ q in r..s, c ω q := by
      dsimp only [A]
      linarith only [he]
    rw [hDiff, ← Real.norm_eq_abs]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := s)
        (f := c ω) (C := C) (fun q _ => by simpa only [Real.norm_eq_abs] using hCabs ω q)
  · intro t ht
    have hν : volume.restrict (Ioc a t) ≤ volume.restrict (Ioc a T) :=
      Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    have hProd : Q.prod (volume.restrict (Ioc a t)) ≤ Q.prod (volume.restrict (Ioc a T)) :=
      Measure.le_iff.mpr fun S hS => by
        rw [Measure.prod_apply hS, Measure.prod_apply hS]
        exact lintegral_mono fun ω => hν _
    have h : ∀ᵐ z ∂Q.prod (volume.restrict (Ioc a t)),
        |if z.2 ≤ T then b z.1 z.2 else 0| ≤ C := by
      filter_upwards [ae_mono hProd hBound] with z hz
      split_ifs with h
      · exact hz
      · simpa using hC
    have hm' : Measurable (fun z : Ω × ℝ => if z.2 ≤ T then b z.1 z.2 else 0) :=
      (hHistory T ⟨haT, le_rfl⟩).mono (sup_le_sup (MeasurableSpace.comap_mono (F.le T)) le_rfl) le_rfl
    have hSlice := (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hm'.abs measurable_const)).1 h
    filter_upwards [hSlice] with ω hω
    change (∫ r in a..t, c ω r) = _
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with r hr hrt
    have hrT := hrt.2.trans ht.2
    rw [if_pos hrT, abs_le] at hr
    exact max_eq_right (hr.1.trans_eq (min_eq_right hr.2).symm) |>.trans (min_eq_right hr.2)

end SBM
