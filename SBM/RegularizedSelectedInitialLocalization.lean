import SBM.SelectedBackwardGapMean
import SBM.CompactNonnegativeTestApproximation
import SBM.SelectionInitialLocalization
import SBM.HeatDuhamelSemigroup
import SBM.PrescribedRegularizedMass

open Filter MeasureTheory ProbabilityTheory Set

namespace SBM

open SelectionInitialLocalization
open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2700000 in
/-- The ordered selected terminal gap has an integrable exponential
weight, from backward heat localization of its prescribed source. -/
theorem PrescribedRegularizedMildOn.selected_initial_exponential_gap_bound
    {η a t : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hat : a ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η t f b u)
    (V : PrescribedRegularizedMildOn W η t f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {β scale center C : ℝ} (hb₀ : 0 ≤ β) (hb₁ : β ≤ 1 / 8) (hScale : 0 < scale)
    (hLag : t - a ≤ scale)
    (hPosU : ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x)
    (hPosV : ∀ x, ∀ᵐ ω ∂P, 0 ≤ v ω t x)
    (hOrd : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, v ω t x ≤ u ω t x)
    :
    let Q := P[|E]
    let S (z : Ω × SpaceTime) := b z.1 z.2.1 z.2.2 - c z.1 z.2.1 z.2.2
    let Z (z : Ω × ℝ) := u z.1 t z.2 - v z.1 t z.2
    (∀ᵐ p ∂Q.prod ((volume.restrict (Ioc a t)).prod volume),
      2 * Real.sqrt scale < |p.2.2 - center| → S p = 0) →
    (∀ᵐ ω ∂Q, ∀ᵐ x ∂volume, u ω a x = v ω a x) →
    (∀ᵐ ω ∂Q, (∫ p in Ioc a t ×ˢ (univ : Set ℝ), |S (ω,p)| ∂intensity) ≤ C) →
    Integrable (fun p => Z p * gapWeight β scale center p.2) (Q.prod volume) ∧
      (∫ ω, (∫ x, (u ω t x - v ω t x) * gapWeight β scale center x) ∂Q) ≤ localizationConstant β * C := by
  intro Q S Z hSupp hAgree hBudget
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQ : Q ≪ P := cond_absolutelyContinuous
  let ν := volume.restrict (Ioc a t)
  let Λ := ν.prod (volume : Measure ℝ)
  have hμ : intensity.restrict (Ioc a t ×ˢ (univ : Set ℝ)) = Λ :=
    intensity_restrict_interval ha.le
  have ht : 0 < t := ha.trans_le hat
  have hu := (U.integrable_and_integral_spatial_field ht le_rfl hf hfI hb hbi hPosU).1
  have hv := (V.integrable_and_integral_spatial_field ht le_rfl hf hfI hc hci hPosV).1
  have hZ : Integrable Z (Q.prod volume) := integrable_cond_initial_event_prod volume hEP (hu.sub hv)
  have hZm : Measurable Z :=
    ((U.predictable.sub V.predictable).mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hOrdQ : ∀ᵐ ω ∂Q, ∀ᵐ x ∂volume, v ω t x ≤ u ω t x := hQ.ae_le hOrd
  have hZ₀ : 0 ≤ᵐ[Q.prod volume] Z :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hZm)).2
      (hOrdQ.mono fun _ hw =>
        hw.mono fun _ hx => sub_nonneg.mpr hx)
  let w := gapWeight β scale center
  have hw : Continuous w := by unfold w gapWeight; fun_prop
  have hw₀ (x : ℝ) : 0 ≤ w x := Real.exp_nonneg _
  obtain ⟨φ, hφ, hφB, hφLim⟩ := exists_compact_nonnegative_test_approximation hw hw₀
  have hSiP : Integrable S (P.prod Λ) := by
    have hi : Integrable S (P.prod intensity) := hbi.sub hci
    rw [← hμ]
    exact hi.mono_measure (Measure.le_iff.mpr fun A hA => by
      rw [Measure.prod_apply hA, Measure.prod_apply hA]
      exact lintegral_mono fun _ => Measure.restrict_le_self _)
  have hSi : Integrable S (Q.prod Λ) := integrable_cond_initial_event_prod Λ hEP hSiP
  have hTotal : (∫ p, |S p| ∂Q.prod Λ) ≤ C := by
    rw [integral_prod _ hSi.abs]
    have hB : ∀ᵐ ω ∂Q, (∫ p, |S (ω,p)| ∂Λ) ≤ C := by
      simpa [← hμ] using hBudget
    have hh := integral_mono_ae hSi.abs.integral_prod_left (integrable_const C) hB
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hh
  have hBounds (n : ℕ) :
      (∫ p, Z p * φ n p.2 ∂Q.prod volume) ≤ localizationConstant β * C := by
    have hAbs (x : ℝ) : |φ n x| ≤ (n : ℝ) :=
      (abs_of_nonneg (hφB n x).1).trans_le ((hφB n x).2.trans (min_le_left _ _))
    have hBack := U.selected_backward_gap_mean hη ha hat hf hfI V hb hc hbi hci hE hEP
      (hφ n).1 (hφ n).2 hAbs hAgree
    let F (z : Ω × SpaceTime) := heatFlow (φ n) (t - z.2.1) z.2.2
    have hF : Measurable F :=
      (measurable_heatFlow_pair (hφ n).1.measurable).comp
        ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk measurable_snd.snd)
    have hP : Integrable (fun p => F p * S p) (Q.prod Λ) :=
      hSi.bdd_mul hF.aestronglyMeasurable ⟨n, fun p => (Real.norm_eq_abs _).trans_le
        (abs_heatFlow_le (hφ n).1.measurable hAbs _ _)⟩
    have hk : Integrable (fun p : Ω × ℝ => φ n p.2 * Z p) (Q.prod volume) :=
      hZ.bdd_mul ((hφ n).1.measurable.comp measurable_snd).aestronglyMeasurable
        ⟨n, fun p => (Real.norm_eq_abs _).trans_le (hAbs p.2)⟩
    have hLeft : (∫ p, Z p * φ n p.2 ∂Q.prod volume) =
        ∫ ω, (∫ x, φ n x * Z (ω,x)) ∂Q := by
      simp_rw [mul_comm (Z _)]
      exact integral_prod _ hk
    have hRight : (∫ p, F p * S p ∂Q.prod Λ) =
        ∫ ω, (∫ r in a..t, ∫ x, F (ω,r,x) * S (ω,r,x)) ∂Q := by
      rw [integral_prod _ hP]
      apply integral_congr_ae
      filter_upwards [hP.prod_right_ae] with ω hw
      rw [integral_prod _ hw, intervalIntegral.integral_of_le hat]
    rw [hLeft, hBack, ← hRight]
    have hEx : ∀ᵐ p ∂Q.prod Λ, p.2.1 ∈ Ioc a t :=
      (Measure.ae_prod_iff_ae_ae ((measurable_fst.comp measurable_snd) measurableSet_Ioc)).2
        (ae_of_all _ fun _ => (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ae_of_all _ fun _ => ht))
    have hdom : (∫ p, F p * S p ∂Q.prod Λ) ≤ ∫ p, localizationConstant β * |S p| ∂Q.prod Λ := by
      refine integral_mono_ae hP (hSi.abs.const_mul _) ?_
      filter_upwards [hEx, hSupp] with p hp hOff
      by_cases hz : |p.2.2 - center| ≤ 2 * Real.sqrt scale
      · have htr : t - p.2.1 ≤ scale := (sub_le_sub_left hp.1.le t).trans hLag
        have hb := (heatFlow_mono_bounded (hφ n).1.measurable
          (measurable_const.min hw.measurable) hAbs
          (fun x => (abs_of_nonneg (le_min (Nat.cast_nonneg _) (hw₀ x))).trans_le (min_le_left _ _))
          (fun x => (hφB n x).2) (t - p.2.1) p.2.2).trans
            (heatFlow_gapWeight_cut_le hb₀ hb₁ hScale htr (Nat.cast_nonneg n) hz)
        have hf₀ : 0 ≤ F p := heatFlow_nonneg_of_nonneg (fun x => (hφB n x).1) _ _
        exact (mul_le_mul_of_nonneg_left (le_abs_self (S p)) hf₀).trans
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      · rw [show S p = 0 from hOff (lt_of_not_ge hz), mul_zero, abs_zero, mul_zero]
    rw [integral_const_mul] at hdom
    exact hdom.trans (mul_le_mul_of_nonneg_left hTotal (by unfold localizationConstant; positivity))
  obtain ⟨hi, hb⟩ := integrable_nonnegative_mul_of_compact_test_bounds hZ hZ₀
    (hw.measurable.comp measurable_snd) (fun p => hw₀ p.2) (fun n => (hφ n).1.measurable.comp measurable_snd)
    (fun n p => ⟨(hφB n p.2).1, (hφB n p.2).2.trans (min_le_left _ _)⟩)
    (fun p => hφLim p.2) hBounds
  exact ⟨hi, (integral_prod _ hi).symm.trans_le hb⟩

end SBM
