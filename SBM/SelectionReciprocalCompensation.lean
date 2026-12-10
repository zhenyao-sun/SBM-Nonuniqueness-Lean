import SBM.TiltedCompensation

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM.SelectionReciprocalCompensation

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private theorem prod_restrict_mono {Q : Measure Ω} [SFinite Q] {s t : Set ℝ} (h : s ⊆ t) :
    Q.prod (volume.restrict s) ≤ Q.prod (volume.restrict t) := by
  rw [← Measure.restrict_univ (μ := Q), Measure.prod_restrict, Measure.prod_restrict]
  exact Measure.restrict_mono (Set.prod_mono Subset.rfl h) le_rfl

private theorem primitive_increment {Q : Measure Ω} [SFinite Q]
    {b : Ω → ℝ → ℝ} {a s t T : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hb : Integrable (uncurry b) (Q.prod (volume.restrict (Ioc a T)))) :
    (fun ω => (∫ r in a..t, b ω r) - (∫ r in a..s, b ω r)) =ᵐ[Q]
      fun ω => ∫ r in s..t, b ω r := by
  filter_upwards [hb.prod_right_ae] with ω hω
  change IntegrableOn (b ω) (Ioc a T) volume at hω
  have ht' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).2
    (hω.mono_set (Ioc_subset_Ioc_right ht))
  have hs' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2
    (hω.mono_set (Ioc_subset_Ioc_right (hst.trans ht)))
  exact intervalIntegral.integral_interval_sub_left ht' hs'

/-- Transfer a stopped test martingale to the terminal density law. The input
cross rate is under the original law and may already include an active-time
indicator. On the zero-density set the input cross rate must vanish. The
density process can remain unstopped when the test and cross rate are stopped. -/
theorem martingale_sub_integrated_reciprocal_on
    (ℱ : Filtration ℝ mΩ) {a T : ℝ} (hT : a ≤ T)
    {D X C : ℝ → Ω → ℝ}
    (hL₀ : ∀ ω, 0 ≤ D T ω) (hmean : (∫ ω, D T ω ∂P) = 1)
    (γ : Ω → ℝ → ℝ) :
    let J := Icc a T
    let F : Filtration J mΩ := ⟨fun t => ℱ t, fun _ _ h => ℱ.mono h, fun t => ℱ.le t⟩
    let Q := likelihoodMeasure P (D T)
    let β := fun ω r => γ ω r / D r ω
    let V := fun t ω => ∫ r in a..t, β ω r
    Martingale (fun t : J => D t) F P →
    (∀ t ∈ J, StronglyMeasurable[ℱ t] (X t)) →
    (∀ t ∈ J, Integrable (D T * X t) P) →
    (∀ t ∈ J, StronglyMeasurable[ℱ t] (V t)) →
    (∀ r ∈ Ioc a T, StronglyMeasurable[ℱ r] (fun ω => γ ω r)) →
    Integrable (uncurry γ) (P.prod (volume.restrict (Ioc a T))) →
    Integrable (uncurry β) (Q.prod (volume.restrict (Ioc a T))) →
    (∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)), D z.2 z.1 = 0 → γ z.1 z.2 = 0) →
    (∀ t ∈ J, C t =ᵐ[P] fun ω => ∫ r in a..t, γ ω r) →
    Martingale (fun t : J => D t * X t - C t) F P →
    Martingale (fun t : J => X t - V t) F Q := by
  intro J F Q β V hD hX hLX hV hγ hγi hβi hzero hC hcomp
  let top : J := ⟨T, hT, le_rfl⟩
  have hLm : Measurable (D T) := (hD.1 top).measurable.mono (ℱ.le T) le_rfl
  have hLi : Integrable (D T) P := hD.integrable top
  have hDce (r : J) : D r =ᵐ[P] P[D T | ℱ r] :=
    (hD.condExp_ae_eq (i := r) (j := top) r.property.2).symm
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  have hi (Y : Ω → ℝ) : Integrable Y Q ↔ Integrable (D T * Y) P := by
    rw [show Q = likelihoodMeasure P (D T) from rfl, likelihoodMeasure,
      integrable_withDensity_iff_integrable_smul' hLm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hL₀ _), smul_eq_mul]
    rfl
  have hCVi {R : Measure Ω} [SFinite R] {b : Ω → ℝ → ℝ}
      (hb : Integrable (uncurry b) (R.prod (volume.restrict (Ioc a T)))) (t : J) :
      Integrable (fun ω => ∫ r in a..t, b ω r) R := by
    simp_rw [intervalIntegral.integral_of_le t.property.1]
    exact (hb.mono_measure (prod_restrict_mono (Ioc_subset_Ioc_right t.property.2))).integral_prod_left
  refine martingale_likelihoodMeasure_sub_of_compensated F hLm hLi hL₀ hmean
    (fun t => hX t t.property) (fun t => hV t t.property)
    (fun t => (hi _).2 (hLX t t.property)) (hCVi hβi)
    (fun t => hLX t t.property) hDce
    (fun t => (hCVi hγi t).congr (hC t t.property).symm) hcomp ?_
  intro s t hst A hA
  have hν : Ioc (s : ℝ) t ⊆ Ioc a T := Ioc_subset_Ioc s.property.1 t.property.2
  have hβst := hβi.mono_measure (prod_restrict_mono hν)
  have heq : (fun z : Ω × ℝ => D z.2 z.1 * β z.1 z.2) =ᵐ[P.prod (volume.restrict (Ioc (s : ℝ) t))]
      uncurry γ := by
    filter_upwards [hzero.filter_mono (ae_mono (prod_restrict_mono hν))] with z hz
    change D z.2 z.1 * (γ z.1 z.2 / D z.2 z.1) = γ z.1 z.2
    by_cases h : D z.2 z.1 = 0
    · rw [h, hz h, zero_mul]
    · rw [mul_div_cancel₀ _ h]
  have hβL : ∀ᵐ r ∂volume.restrict (Ioc (s : ℝ) t), Integrable (fun ω => D T ω * β ω r) P := by
    filter_upwards [hβst.prod_left_ae] with r hr
    exact (hi _).1 hr
  have hβm (r : ℝ) (hr : r ∈ Ioc (s : ℝ) t) : StronglyMeasurable[ℱ r] (fun ω => β ω r) := by
    letI : MeasurableSpace Ω := ℱ r
    exact ((hγ r ⟨s.property.1.trans_lt hr.1, hr.2.trans t.property.2⟩).measurable.div
      (hD.1 ⟨r, (s.property.1.trans_lt hr.1).le, hr.2.trans t.property.2⟩).measurable).stronglyMeasurable
  have htransfer := setIntegral_drift_likelihoodMeasure ℱ hLm hLi hL₀ hmean
    hst hA β (fun ω r => D r ω) hβm hβL
    (fun r hr => hDce ⟨r, (s.property.1.trans_lt hr.1).le, hr.2.trans t.property.2⟩)
    hβst ((hγi.mono_measure (prod_restrict_mono hν)).congr heq.symm)
  change (∫ ω in A, V t ω - V s ω ∂Q) = ∫ ω in A, C t ω - C s ω ∂P
  calc
    _ = ∫ ω in A, (∫ r in (s : ℝ)..t, β ω r) ∂Q :=
      integral_congr_ae ((primitive_increment s.property.1 hst t.property.2 hβi).filter_mono
        (ae_mono Measure.restrict_le_self))
    _ = ∫ ω in A, (∫ r in (s : ℝ)..t, D r ω * β ω r) ∂P := htransfer
    _ = ∫ ω in A, (∫ r in (s : ℝ)..t, γ ω r) ∂P := by
      apply integral_congr_ae
      filter_upwards [(Measure.ae_ae_of_ae_prod heq).filter_mono (ae_mono Measure.restrict_le_self)]
        with ω hω
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
      exact integral_congr_ae hω
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(primitive_increment s.property.1 hst t.property.2 hγi).filter_mono
        (ae_mono Measure.restrict_le_self), (hC t t.property).filter_mono
        (ae_mono Measure.restrict_le_self), (hC s s.property).filter_mono
        (ae_mono Measure.restrict_le_self)] with ω hω ht hs
      rw [ht, hs, hω]

/-- Terminal-likelihood compensation on an initial time interval. -/
theorem martingale_sub_integrated_reciprocal
    (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 ≤ T)
    {D X C : ℝ → Ω → ℝ}
    (hL₀ : ∀ ω, 0 ≤ D T ω) (hmean : (∫ ω, D T ω ∂P) = 1)
    (γ : Ω → ℝ → ℝ) :
    let J := Icc (0 : ℝ) T
    let F : Filtration J mΩ := ⟨fun t => ℱ t, fun _ _ h => ℱ.mono h, fun t => ℱ.le t⟩
    let Q := likelihoodMeasure P (D T)
    let β := fun ω r => γ ω r / D r ω
    let V := fun t ω => ∫ r in (0 : ℝ)..t, β ω r
    Martingale (fun t : J => D t) F P →
    (∀ t ∈ J, StronglyMeasurable[ℱ t] (X t)) →
    (∀ t ∈ J, Integrable (D T * X t) P) →
    (∀ t ∈ J, StronglyMeasurable[ℱ t] (V t)) →
    (∀ r ∈ Ioc 0 T, StronglyMeasurable[ℱ r] (fun ω => γ ω r)) →
    Integrable (uncurry γ) (P.prod (volume.restrict (Ioc 0 T))) →
    Integrable (uncurry β) (Q.prod (volume.restrict (Ioc 0 T))) →
    (∀ᵐ z ∂P.prod (volume.restrict (Ioc 0 T)), D z.2 z.1 = 0 → γ z.1 z.2 = 0) →
    (∀ t ∈ J, C t =ᵐ[P] fun ω => ∫ r in (0 : ℝ)..t, γ ω r) →
    Martingale (fun t : J => D t * X t - C t) F P →
    Martingale (fun t : J => X t - V t) F Q :=
  martingale_sub_integrated_reciprocal_on ℱ hT hL₀ hmean γ

end SBM.SelectionReciprocalCompensation
