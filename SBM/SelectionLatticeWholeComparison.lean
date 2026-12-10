import SBM.SelectionLatticeSiteIto

namespace SBM.SelectionLatticeCoordinate

open MeasureTheory Set Filter
open SBM.SelectionLatticeNegativePart SBM.SelectionLatticeDuhamel SBM.SelectionLatticeMild

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem abs_cellSource_le {h : ℝ} (hh : 0 < h) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {C : ℝ} (hC : ∀ ω r x, |b ω r x| ≤ C) (i : ℤ) (r : ℝ) (ω : Ω) :
    |cellSource h b ω r i| ≤ C := by
  let μ := volume.restrict (SelectionLatticeWalshCells.cell h i)
  have hvol : μ univ = ENNReal.ofReal h := by
    rw [Measure.restrict_apply_univ, SelectionLatticeWalshCells.volume_cell]
  letI : IsFiniteMeasure μ := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hM : Measurable (b ω r) := (hb.mono F.predictable_le le_rfl).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi : Integrable (b ω r) μ :=
    (integrable_const C).mono' hM.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC ω r x)
  have H := abs_integral_le_integral_abs.trans
    (integral_mono hi.abs (integrable_const C) (hC ω r))
  have H' : (∫ _ : ℝ, C ∂μ) = h * C := by
    rw [integral_const, measureReal_def, hvol, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
  rw [H'] at H
  rw [cellSource, abs_mul, abs_of_nonneg (inv_nonneg.mpr hh.le)]
  exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hh.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul])

private theorem coordinate_moment_gap_sq {T h : ℝ} (hT : 0 ≤ T) (W : WhiteNoise F)
    (σ : ℝ → ℝ) (f g : ℤ → ℝ) (b c u v : Field Ω)
    (hu : IsLatticeMild W h σ f b u) (hv : IsLatticeMild W h σ g c v)
    (Y U : ℤ → ℝ → Ω → ℝ)
    (hY : ∀ j r, r ∈ Icc 0 T → Y j r =ᵐ[P] fun ω => u ω r (site h j))
    (hU : ∀ j r, r ∈ Icc 0 T → U j r =ᵐ[P] fun ω => v ω r (site h j)) :
    ∃ K, ∀ i t, t ∈ Icc 0 T → Integrable (fun ω => (coordinateGap Y U i t ω) ^ 2) P ∧
      (∫ ω, (coordinateGap Y U i t ω) ^ 2 ∂P) ≤ K := by
  obtain ⟨A, hA⟩ := hu.2.2.2.1 T hT
  obtain ⟨B, hB⟩ := hv.2.2.2.1 T hT
  refine ⟨2 * (A + B), fun i t ht => ?_⟩
  have hu' := hA t ht (site h i)
  have hv' := hB t ht (site h i)
  let G (ω : Ω) := 2 * ((u ω t (site h i)) ^ 2 + (v ω t (site h i)) ^ 2)
  have hG : Integrable G P := (hu'.1.add hv'.1).const_mul 2
  have hdom : ∀ᵐ ω ∂P, (coordinateGap Y U i t ω) ^ 2 ≤ G ω := by
    filter_upwards [hY i t ht, hU i t ht] with ω hYω hUω
    dsimp only [coordinateGap, G]
    rw [hYω, hUω]
    nlinarith only [sq_nonneg (u ω t (site h i) + v ω t (site h i))]
  have hM : AEStronglyMeasurable (fun ω => (coordinateGap Y U i t ω) ^ 2) P := by
    have hm (w : Field Ω)
        (hw : Measurable[F.predictable] (fun z : Ω × SpaceTime => w z.1 z.2.1 z.2.2)) :
        Measurable (fun ω => w ω t (site h i)) :=
      (hw.comp (F.measurable_predictable_eval t (site h i) ht.1)).mono (F.filtration.le t) le_rfl
    exact (((hm u hu.1).aestronglyMeasurable.congr (hY i t ht).symm).sub
      ((hm v hv.1).aestronglyMeasurable.congr (hU i t ht).symm)).pow 2
  have hi := hG.mono' hM (hdom.mono fun ω H => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact H)
  refine ⟨hi, (integral_mono_ae hi hG hdom).trans ?_⟩
  have hsplit : (∫ ω, G ω ∂P) =
      2 * ((∫ ω, (u ω t (site h i)) ^ 2 ∂P) + ∫ ω, (v ω t (site h i)) ^ 2 ∂P) := by
    unfold G
    rw [integral_const_mul, integral_add hu'.1 hv'.1]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (add_le_add hu'.2 hv'.2) (by norm_num)

set_option maxHeartbeats 1300000 in
/-- Ordered initial profiles and ordered bounded predictable sources give
simultaneously ordered continuous versions of the two regularized
whole-lattice mild fields driven by the same white noise. -/
theorem regularized_lattice_coordinate_comparison (W : WhiteNoise F) {h η T : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hT : 0 < T) (f g : ℤ → ℝ) (b c u v : Field Ω)
    (hu : IsLatticeMild W h (regularizedCoeff η) f b u)
    (hv : IsLatticeMild W h (regularizedCoeff η) g c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    {F₀ G₀ B C : ℝ} (hfB : ∀ j, |f j| ≤ F₀) (hgB : ∀ j, |g j| ≤ G₀)
    (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C) (hB : ∀ ω r x, |b ω r x| ≤ B) (hC : ∀ ω r x, |c ω r x| ≤ C)
    (hf : ∀ j, g j ≤ f j) (horder : ∀ ω r x, c ω r x ≤ b ω r x) :
    ∃ Y U : ℤ → ℝ → Ω → ℝ,
      (∀ i t, t ∈ Icc 0 T → Y i t =ᵐ[P] fun ω => u ω t (site h i)) ∧
      (∀ i t, t ∈ Icc 0 T → U i t =ᵐ[P] fun ω => v ω t (site h i)) ∧
      (∀ i, Adapted F.filtration (Y i)) ∧ (∀ i, Adapted F.filtration (U i)) ∧
      (∀ i ω, Continuous fun t => Y i t ω) ∧ (∀ i ω, Continuous fun t => U i t ω) ∧
      (∀ᵐ ω ∂P, ∀ i t, t ∈ Icc 0 T → U i t ω ≤ Y i t ω) := by
  obtain ⟨Y₀, M, k, hk, _, hYa, _, hMc, hM, hYe, hYp⟩ :=
    exists_continuous_coordinates W hh hη hT f b u hu hb hfB hB₀ hB
  obtain ⟨U₀, N, l, hl, _, hUa, _, hNc, hN, hUe, hUp⟩ :=
    exists_continuous_coordinates W hh hη hT g c v hv hc hgB hC₀ hC
  have hYC (j : ℤ) : ∀ᵐ ω ∂P, Y₀ j 0 ω = f j ∧ ContinuousOn (fun t => Y₀ j t ω) (Icc 0 T) :=
    hYp.mono fun ω H => ⟨(H j).1, (H j).2.1⟩
  have hUC (j : ℤ) : ∀ᵐ ω ∂P, U₀ j 0 ω = g j ∧ ContinuousOn (fun t => U₀ j t ω) (Icc 0 T) :=
    hUp.mono fun ω H => ⟨(H j).1, (H j).2.1⟩
  choose Y hY hYc hY₀ hYY using fun j =>
    exists_clamped_continuous_version hT.le (Y₀ j) (hYa j) (hYC j)
  choose U hU hUc hU₀ hUU using fun j =>
    exists_clamped_continuous_version hT.le (U₀ j) (hUa j) (hUC j)
  have hYe' (j : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) : Y j t =ᵐ[P] fun ω => u ω t (site h j) := by
    have H : Y j t =ᵐ[P] Y₀ j t := (hYY j).mono fun ω hω => hω t ht
    exact H.trans (hYe j t ht)
  have hUe' (j : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) : U j t =ᵐ[P] fun ω => v ω t (site h j) := by
    have H : U j t =ᵐ[P] U₀ j t := (hUU j).mono fun ω hω => hω t ht
    exact H.trans (hUe j t ht)
  have hYm (j : ℤ) : Measurable (Function.uncurry (Y j)) :=
    measurable_uncurry_of_continuous_of_measurable (hYc j)
      (fun t => (hY j t).measurable.mono (F.filtration.le _) le_rfl)
  have hUm (j : ℤ) : Measurable (Function.uncurry (U j)) :=
    measurable_uncurry_of_continuous_of_measurable (hUc j)
      (fun t => (hU j t).measurable.mono (F.filtration.le _) le_rfl)
  obtain ⟨K, hK⟩ := coordinate_moment_gap_sq hT.le W (regularizedCoeff η) f g b c u v hu hv Y U hYe' hUe'
  have hZpath (i : ℤ) : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      coordinateGap Y U i t ω = f i - g i +
        (∫ r in Ioc 0 t, neighborDrift h (fun j => coordinateGap Y U j r ω) i +
          coordinateSourceGap h b c i r ω) + (M i t ω - N i t ω) := by
    filter_upwards [hYp, hUp, ae_all_iff.mpr hYY, ae_all_iff.mpr hUU] with ω HY HU HYY HUU
    intro t ht
    obtain ⟨hyi, hy⟩ := (HY i).2.2 t ht
    obtain ⟨hui, hu'⟩ := (HU i).2.2 t ht
    have hInt : (∫ r in Ioc 0 t, neighborDrift h (fun j => coordinateGap Y U j r ω) i +
        coordinateSourceGap h b c i r ω) =
        (∫ r in Ioc 0 t, neighborDrift h (fun j => Y₀ j r ω) i + cellSource h b ω r i) -
          ∫ r in Ioc 0 t, neighborDrift h (fun j => U₀ j r ω) i + cellSource h c ω r i := by
      rw [← integral_sub hyi hui]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have H : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
      simp only [coordinateGap, coordinateSourceGap, neighborDrift_real, HYY _ _ H, HUU _ _ H]
      ring
    rw [coordinateGap, HYY i t ht, HUU i t ht, hy, hu', hInt]
    ring
  have hgapWalsh (i : ℤ) :
      (subtractWalshInputs (k i) (l i)).val =ᵐ[noiseProductMeasure P] fun z =>
        localRow h T i z.2 * (regularizedCoeff η (Y i z.2.1 z.1) -
          regularizedCoeff η (U i z.2.1 z.1)) := by
    filter_upwards [local_coefficient_ae_eq W hh f b u hu i (Y i) (hYm i) (hYe' i),
      local_coefficient_ae_eq W hh g c v hv i (U i) (hUm i) (hUe' i)] with z h₁ h₂
    change (k i).val z - (l i).val z = _
    rw [hk, hl, h₁, h₂]
    exact (mul_sub _ _ _).symm
  have HB (i : ℤ) (t : ℝ) (ω : Ω) : |coordinateSourceGap h b c i t ω| ≤ B + C :=
    (abs_sub _ _).trans (add_le_add (abs_cellSource_le hh b hb hB i t ω)
      (abs_cellSource_le hh c hc hC i t ω))
  have hqM (i : ℤ) : Measurable (Function.uncurry (coordinateSourceGap h b c i)) :=
    (measurable_cellSource h b hb i).sub (measurable_cellSource h c hc i)
  have hTest (ε : ℝ) (hε : 0 < ε) (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ ω, smoothNeg ε (coordinateGap Y U i t ω) ∂P) = smoothNeg ε (f i - g i) +
        ∫ s in Ioc 0 t, ∫ ω, smoothTestRate ε (2 * h ^ 2)⁻¹ (coordinateGap Y U)
          (coordinateSourceGap h b c) (coordinateNoiseGap h η Y U) i s ω ∂P := by
    have hZ (r : ℝ) (hr : r ∈ Icc 0 t) :
        (fun ω => M i r ω - N i r ω) =ᵐ[P] W.walshProcess (subtractWalshInputs (k i) (l i)) r := by
      filter_upwards [hM i r, hN i r, walshProcess_subtractWalshInputs W (k i) (l i) r] with ω hm hn hmn
      rw [hm, hn, hmn]
    have H := expected_regularized_site_gap W hh hη ht.1 ht.2 hε i Y U
      (coordinateSourceGap h b c i) (fun r ω => M i r ω - N i r ω)
      (subtractWalshInputs (k i) (l i)) hY hU hYc hUc (fun j => f j - g j) rfl
      (fun j ω => by rw [coordinateGap, hY₀ j ω, hU₀ j ω])
      (hqM i) (add_nonneg hB₀ hC₀) (HB i)
      (fun j r hr => hK j r ⟨hr.1, hr.2.trans ht.2⟩)
      (fun ω => (hMc i ω).sub (hNc i ω)) hZ (hgapWalsh i)
      ((hZpath i).mono fun ω H r hr => H r ⟨hr.1, hr.2.trans ht.2⟩)
    simpa only [smoothTestRate, neighborDrift_real, div_eq_mul_inv, mul_comm, add_comm] using H
  refine ⟨Y, U, hYe', hUe', hY, hU, hYc, hUc, ?_⟩
  exact ae_coordinate_order_of_expected_test W hh hη hT.le f g b c u v hu hv hb hc hf
    hB hC horder Y U hYm hUm hYe' hUe'
    (Eventually.of_forall fun ω i => (hYc i ω).continuousOn)
    (Eventually.of_forall fun ω i => (hUc i ω).continuousOn) hTest

end SBM.SelectionLatticeCoordinate
