import SBM.RegularizedFrozenMassMoments
import SBM.FrozenInitialConditioning

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1300000 in
/-- The actual continuous gap normalized by its random mass at the
freeze is a mean-one martingale under a start-measurable event on
which the initial gap has a positive lower bound. -/
theorem RegularizedReplayState.exists_frozen_conditional_gap_mass
    {η a T A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hStart : ∀ ω ∈ E, δ ≤ ∫ x, U.field ω a x - V.field ω a x) :
    let S := T - a
    let Q := P[|E]
    let F' := reindexFiltration F.filtration (frozenSlabTime a S) (monotone_frozenSlabTime a S)
    let z (ω : Ω) := ∫ x, U.field ω a x - V.field ω a x
    let w := E.indicator (fun ω => (z ω)⁻¹)
    StronglyMeasurable[F.filtration a] w ∧ (∀ ω, w ω ∈ Icc 0 δ⁻¹) ∧
    ∃ M : ℝ → Ω → ℝ,
      Martingale M F' Q ∧ (∀ ω, Continuous (fun r => M r ω)) ∧
      (∀ r ∈ Icc 0 S, M r =ᵐ[Q] fun ω => w ω * ∫ x, U.field ω (a + r) x - V.field ω (a + r) x) ∧
      (M 0 =ᵐ[Q] fun _ => 1) ∧
      (∀ r ∈ Icc 0 S, 0 ≤ᵐ[Q] M r) ∧
      MemLp (uncurry M) 2 ((volume.restrict (Ioc 0 S)).prod Q) := by
  intro S Q F' z w
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  have hEQ : ∀ᵐ ω ∂Q, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  have hS : 0 ≤ S := sub_nonneg.mpr haT
  have hZ : Measurable[F.filtration a] z := by
    have hU := F.measurable_predictable_section U.field_predictable a
    have hV := F.measurable_predictable_section V.field_predictable a
    letI : MeasurableSpace Ω := F.filtration a
    exact ((hU.sub hV).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hw : StronglyMeasurable[F.filtration a] w := (hZ.inv.indicator hE).stronglyMeasurable
  have hwB (ω : Ω) : w ω ∈ Icc 0 δ⁻¹ := by
    by_cases h : ω ∈ E
    · change 0 ≤ w ω ∧ w ω ≤ δ⁻¹
      rw [show w ω = (z ω)⁻¹ from indicator_of_mem h _]
      exact ⟨inv_nonneg.mpr (hδ.le.trans (hStart ω h)), inv_anti₀ hδ (hStart ω h)⟩
    · simp [w, h, hδ.le]
  obtain ⟨L, hL, hLc, hLe, _, hLp⟩ :=
    U.exists_frozen_shifted_mass_moments_unbounded hη hf hfI hBf ha haT hSupU hPosU
  obtain ⟨J, hJ, hJc, hJe, _, hJp⟩ :=
    V.exists_frozen_shifted_mass_moments_unbounded hη hf hfI hBf ha haT hSupV hPosV
  let M (r : ℝ) (ω : Ω) := w ω * (L r ω - J r ω)
  have hwm (r : ℝ) : StronglyMeasurable[F' r] w :=
    hw.mono (F.filtration.mono (le_add_of_nonneg_right (le_min hS (le_max_left _ _))))
  have hwN (ω : Ω) : ‖w ω‖ ≤ δ⁻¹ := (Real.norm_of_nonneg (hwB ω).1).trans_le (hwB ω).2
  have hM : Martingale M F' Q :=
    martingale_cond_initial_event hEP (frozenSlab_initial_event hS hE)
      (martingale_mul_initial_weight (hL.sub hJ) hwm hwN)
  have hMc (ω : Ω) : Continuous (fun r => M r ω) := continuous_const.mul ((hLc ω).sub (hJc ω))
  have hMe (r : ℝ) (hr : r ∈ Icc 0 S) :
      M r =ᵐ[Q] fun ω => w ω * ∫ x, U.field ω (a + r) x - V.field ω (a + r) x := by
    have ht : a + r ∈ Ioc 0 T := ⟨ha.trans_le (le_add_of_nonneg_right hr.1),
      by have h := hr.2; dsimp [S] at h; linarith⟩
    have hiU := (U.integrable_spatial_field hη hf hfI hBf ht.1 hSupU
        fun ω x => hPosU ω _ x ht).prod_right_ae
    have hiV := (V.integrable_spatial_field hη hf hfI hBf ht.1 hSupV
        fun ω x => hPosV ω _ x ht).prod_right_ae
    filter_upwards [hQP.ae_le (hLe r hr), hQP.ae_le (hJe r hr), hQP.ae_le hiU, hQP.ae_le hiV]
      with ω hle hje hi hj
    simp only [M, hle, hje, integral_sub hi hj]
  have hM₀ : M 0 =ᵐ[Q] fun _ => 1 := by
    filter_upwards [hMe 0 ⟨le_rfl, hS⟩, hEQ] with ω he h
    have hz₀ : z ω ≠ 0 := (hδ.trans_le (hStart ω h)).ne'
    simpa only [add_zero, w, indicator_of_mem h, ← show z ω =
      (∫ x, U.field ω a x - V.field ω a x) from rfl, inv_mul_cancel₀ hz₀] using he
  have hMpos (r : ℝ) (hr : r ∈ Icc 0 S) : 0 ≤ᵐ[Q] M r := by
    have hr' : a + r ∈ Icc a T := ⟨le_add_of_nonneg_right hr.1, by
      have h := hr.2; dsimp [S] at h; linarith⟩
    filter_upwards [hMe r hr, hQP.ae_le (hOrd _ hr')] with ω he ho
    rw [he]
    exact mul_nonneg (hwB ω).1 (integral_nonneg fun x => sub_nonneg.mpr (ho x))
  let ν := volume.restrict (Ioc (0 : ℝ) S)
  have hsP : MeasurePreserving Prod.swap (P.prod ν) (ν.prod P) := Measure.measurePreserving_swap
  have hsQ : MeasurePreserving Prod.swap (ν.prod Q) (Q.prod ν) := Measure.measurePreserving_swap
  have hLj : MemLp (fun p : ℝ × Ω => L p.1 p.2 - J p.1 p.2) 2 (ν.prod Q) :=
    (memLp_cond_initial_event_prod ν hEP ((hLp.sub hJp).comp_measurePreserving hsP)).comp_measurePreserving hsQ
  have hwM : Measurable w := hw.measurable.mono (F.filtration.le a) le_rfl
  have hMp : MemLp (uncurry M) 2 (ν.prod Q) :=
    (hLj.norm.const_mul (δ⁻¹)).mono'
      ((hwM.comp measurable_snd).aestronglyMeasurable.mul hLj.aestronglyMeasurable)
      (ae_of_all _ fun p => by
        change ‖w p.2 * (L p.1 p.2 - J p.1 p.2)‖ ≤ δ⁻¹ * ‖L p.1 p.2 - J p.1 p.2‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hwN p.2) (norm_nonneg _))
  exact ⟨hw, hwB, M, hM, hMc, hMe, hM₀, hMpos, hMp⟩

end SBM
