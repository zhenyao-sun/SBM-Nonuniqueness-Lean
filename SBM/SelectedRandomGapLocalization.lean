import SBM.RegularizedSelectedInitialLocalization
import SBM.FiniteSelectionCells
import SBM.SelectionCenterDiscretization

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionInitialLocalization
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2600000 in
/-- Localize the initial ordered gap at the actual bounded random
center. Start-measurable cells preserve the chosen interval and the
Gaussian weight up to fixed changes of scale. -/
theorem PrescribedRegularizedMildOn.selected_random_exponential_gap_bound
    {η s m : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (hm : 0 < m)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η (s+m) f b u)
    (V : PrescribedRegularizedMildOn W η (s+m) f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E) (hEP : P E ≠ 0)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 8)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) {R : ℝ} (hRX : ∀ ω, |X ω| ≤ R)
    (hPosU : ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω (s+m) x)
    (hPosV : ∀ x, ∀ᵐ ω ∂P, 0 ≤ v ω (s+m) x)
    (hOrd : ∀ᵐ ω ∂P, ∀ᵐ x : ℝ, v ω (s+m) x ≤ u ω (s+m) x) :
    let Q := P[|E]
    let S (p : Ω × SpaceTime) := b p.1 p.2.1 p.2.2 - c p.1 p.2.1 p.2.2
    (∀ᵐ p ∂Q.prod ((volume.restrict (Ioc s (s+m))).prod volume),
      2 * Real.sqrt m < |p.2.2-X p.1| → S p = 0) →
    (∀ᵐ ω ∂Q, ∀ᵐ x : ℝ, u ω s x = v ω s x) →
    (∀ᵐ ω ∂Q, (∫ p in Ioc s (s+m) ×ˢ (univ : Set ℝ), |S (ω,p)| ∂intensity) ≤ C) →
    let T (ω : Ω) := ∫ x, (u ω (s+m) x - v ω (s+m) x) * gapWeight (β/2) (4*m) (X ω) x
    Integrable T Q ∧ (∫ ω, T ω ∂Q) ≤ Real.exp β * (localizationConstant β * C) ∧
      (∀ᵐ ω ∂Q, Integrable (fun x => (u ω (s+m) x - v ω (s+m) x) *
        gapWeight (β/2) (4*m) (X ω) x)) := by
  intro Q S hSupp hAgree hBudget T
  let a := Real.sqrt m
  have ha : 0 < a := Real.sqrt_pos.mpr hm
  let t := s + m
  obtain ⟨Y, hY, hFinite, hDist⟩ := @bounded_center_finite_approximation Ω (F.filtration s) X hX R a ha hRX
  have hYm := hY.mono (F.filtration.le s) le_rfl
  have hXm := hX.mono (F.filtration.le s) le_rfl
  have hScale : 0 < 4*m := by positivity
  have hSqrt : Real.sqrt (4*m) = 2*a := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num, show Real.sqrt m = a from rfl]
  have hLag : t - s ≤ 4*m := by dsimp [t]; linarith
  let gap (ω : Ω) (x : ℝ) := u ω t x - v ω t x
  have hGap : Measurable (fun z : Ω × ℝ => gap z.1 z.2) :=
    ((U.predictable.sub V.predictable).mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hGapp : Measurable (fun z : Ω × ℝ =>
      gap z.1 z.2 * gapWeight (β/2) (4*m) (X z.1) z.2) := by
    have hZ := (measurable_snd.sub (hXm.comp measurable_fst)).pow_const 2
    exact hGap.mul (((hZ.const_mul (β/2)).div_const (4*m)).exp)
  have hT : Measurable T := hGapp.stronglyMeasurable.integral_prod_right'.measurable
  have hCells (y : ℝ) (hy : P (E ∩ Y ⁻¹' {y}) ≠ 0) :
      let Q' := P[|E ∩ Y ⁻¹' {y}]
      Integrable T Q' ∧ (∫ ω, T ω ∂Q') ≤ Real.exp β * (localizationConstant β * C) ∧
        ∀ᵐ ω ∂Q', Integrable (fun x => gap ω x * gapWeight (β/2) (4*m) (X ω) x) := by
    intro Q'
    let E' := E ∩ Y ⁻¹' {y}
    have hE' := hE.inter (hY (measurableSet_singleton y))
    have hAC : Q' ≪ Q := Measure.smul_absolutelyContinuous.trans
      ((Measure.restrict_mono inter_subset_left le_rfl).absolutelyContinuous.trans
        (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))))
    have hAC' : Q' ≪ P := cond_absolutelyContinuous
    have hCY : ∀ᵐ ω ∂Q', Y ω = y := Measure.smul_absolutelyContinuous.ae_le
      ((ae_restrict_mem (F.filtration.le s _ hE')).mono fun _ h => h.2)
    have hNear : ∀ᵐ ω ∂Q', |X ω-y| ≤ a :=
      hCY.mono fun ω hω => hω ▸ hDist ω
    let Λ := (volume.restrict (Ioc s t)).prod (volume : Measure ℝ)
    have hLoc : ∀ᵐ p ∂Q'.prod Λ, 2 * Real.sqrt (4*m) < |p.2.2-y| → S p = 0 := by
      have hS₀ := (hAC.prod (Measure.AbsolutelyContinuous.rfl : Λ ≪ Λ)).ae_le hSupp
      have hNear' : ∀ᵐ p ∂Q'.prod Λ, |X p.1-y| ≤ a :=
        (Measure.quasiMeasurePreserving_fst (μ := Q') (ν := Λ)).ae hNear
      filter_upwards [hS₀, hNear'] with p hp hq
      intro hFar
      apply hp
      have ht' := abs_add_le (p.2.2-X p.1) (X p.1-y)
      rw [sub_add_sub_cancel] at ht'
      rw [hSqrt] at hFar
      dsimp only [a] at hq
      linarith
    obtain ⟨hI, hMean⟩ := U.selected_initial_exponential_gap_bound hη hs (le_add_of_nonneg_right hm.le)
      hf hfI V hb hc hbi hci hE' hy hβ₀ hβ hScale hLag hPosU hPosV hOrd
      hLoc (hAC.ae_le hAgree) (hAC.ae_le hBudget)
    let T' (ω : Ω) := ∫ x, gap ω x * gapWeight β (4*m) y x
    have hDom : ∀ᵐ ω ∂Q', 0 ≤ T ω ∧ T ω ≤ Real.exp β * T' ω ∧
        Integrable (fun x => gap ω x * gapWeight (β/2) (4*m) (X ω) x) := by
      filter_upwards [hNear,hAC'.ae_le hOrd,hI.prod_right_ae] with ω hω hO hIω
      have hω' : |X ω-y| ≤ Real.sqrt (4*m) := by rw [hSqrt]; linarith
      have hV₀ : ∀ᵐ x : ℝ, 0 ≤ gap ω x := hO.mono fun _ h => sub_nonneg.mpr h
      have hDomPt : ∀ᵐ x : ℝ, gap ω x * gapWeight (β/2) (4*m) (X ω) x ≤
          Real.exp β * (gap ω x * gapWeight β (4*m) y x) := by
        filter_upwards [hV₀] with x hx
        have h' := exp_gapWeight_move_center_le (x := y) (y := X ω) (z := x) hScale
          (div_nonneg hβ₀ (by norm_num : (0 : ℝ) ≤ 2)) (by rwa [abs_sub_comm])
        have hG : gapWeight (β/2) (4*m) (X ω) x ≤ Real.exp β * gapWeight β (4*m) y x := by
          convert h' using 1 <;> unfold gapWeight <;> ring_nf
        exact (mul_le_mul_of_nonneg_left hG hx).trans_eq (by ring)
      have hMeas : Measurable (fun x => gap ω x * gapWeight (β/2) (4*m) (X ω) x) :=
        hGapp.comp (measurable_const.prodMk measurable_id)
      have hPos : ∀ᵐ x : ℝ, 0 ≤ gap ω x * gapWeight (β/2) (4*m) (X ω) x :=
        hV₀.mono fun _ hx => mul_nonneg hx (Real.exp_nonneg _)
      have hInt := (hIω.const_mul (Real.exp β)).mono' hMeas.aestronglyMeasurable
        ((hPos.and hDomPt).mono fun _ hw => (Real.norm_of_nonneg hw.1).trans_le hw.2)
      exact ⟨integral_nonneg_of_ae hPos, (integral_mono_ae hInt
        (hIω.const_mul (Real.exp β)) hDomPt).trans_eq (integral_const_mul _ _), hInt⟩
    have hT'i := hI.integral_prod_left.const_mul (Real.exp β)
    have hTi : Integrable T Q' := hT'i.mono' hT.aestronglyMeasurable
      (hDom.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2.1)
    refine ⟨hTi,(integral_mono_ae hTi hT'i (hDom.mono fun _ h => h.2.1)).trans ?_,
      hDom.mono fun _ h => h.2.2⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMean (Real.exp_nonneg _)
  have hBound := integrable_cond_finite_cells (F.filtration.le s _ hE) hEP hYm hFinite
    (fun y _ hy => ⟨(hCells y hy).1,(hCells y hy).2.1⟩)
  exact ⟨hBound.1,hBound.2,ae_cond_finite_cells (F.filtration.le s _ hE) hYm hFinite
    (fun y _ hy => (hCells y hy).2.2)⟩

end SBM
