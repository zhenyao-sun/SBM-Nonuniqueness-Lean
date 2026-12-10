import SBM.SelectionLatticeHeatVariation

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionLatticeHeatConvergence

open SBM.SelectionLatticeHeatEnergy
open private amplitude gaussian phase band amplitude_le tendsto_amplitude cellCenter tendsto_cellCenter
  norm_phase_integrand measurable_phase_integrand gaussian_phase_integral row_density_eq_integral
  from SBM.SelectionLatticeHeatConvergence
open private integrable_realCellRow realCellRow_zero_eq_spatialRow
  from SBM.SelectionLatticeHeatVariation

private theorem tendsto_amplitude_joint {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    Tendsto (fun q : ℝ × ℝ => amplitude q.1 q.2 ξ) ((𝓝[>] 0) ×ˢ 𝓝 t)
      (𝓝 (gaussian t ξ)) := by
  have hAmp := (tendsto_amplitude t ξ).comp
    (tendsto_fst : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 t) (𝓝[>] (0 : ℝ)))
  have hT := (tendsto_snd : Tendsto Prod.snd ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 t) (𝓝 t))
  have hRatio : Tendsto (fun q : ℝ × ℝ => q.2 / t) ((𝓝[>] 0) ×ˢ 𝓝 t) (𝓝 1) := by
    simpa only [div_self ht.ne'] using hT.div_const t
  have hR := hAmp.rpow hRatio (Or.inr zero_lt_one)
  simp only [Real.rpow_one] at hR
  refine hR.congr' ?_
  have hM : ∀ᶠ q : ℝ × ℝ in (𝓝[>] 0) ×ˢ 𝓝 t, 0 < q.1 :=
    (tendsto_fst : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 t) (𝓝[>] (0 : ℝ))).eventually
      self_mem_nhdsWithin
  filter_upwards [hM, hT.eventually (Ioi_mem_nhds ht)] with p hm hp
  change amplitude p.1 t ξ ^ (p.2 / t) = amplitude p.1 p.2 ξ
  by_cases hb : p.1 * ξ ∈ band
  · simp only [amplitude, indicator_of_mem hb]
    rw [← Real.exp_mul]
    congr 1
    field_simp [ht.ne', hm.ne']
  · simp only [amplitude, indicator_of_notMem hb, Real.zero_rpow (div_ne_zero (ne_of_gt hp) ht.ne')]

set_option maxHeartbeats 650000 in
/-- The Fourier cell row converges also when its positive lag is allowed
to converge to the observation lag. -/
theorem tendsto_realCellRow_joint {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun q : ℝ × ℝ => realCellRow q.1 q.2 x y) ((𝓝[>] 0) ×ˢ 𝓝 t)
      (𝓝 (heatKernel t (x - y))) := by
  let z := y - x
  have hM : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ 𝓝 t, 0 < p.1 :=
    (tendsto_fst : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 t) (𝓝[>] (0 : ℝ))).eventually
      self_mem_nhdsWithin
  have hT := (tendsto_snd : Tendsto Prod.snd ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 t) (𝓝 t))
  have hNear : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ 𝓝 t, t / 2 < p.2 :=
    hT.eventually (Ioi_mem_nhds (half_lt_self ht))
  have hCenter := (tendsto_cellCenter z).comp
    (tendsto_fst : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 t) (𝓝[>] (0 : ℝ)))
  have hlim : Tendsto (fun q : ℝ × ℝ =>
      ∫ ξ, (amplitude q.1 q.2 ξ : ℂ) * phase ξ (cellCenter q.1 z))
      ((𝓝[>] 0) ×ˢ 𝓝 t) (𝓝 (∫ ξ, (gaussian t ξ : ℂ) * phase ξ z)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ξ => Real.exp (-(4 * t) * ξ ^ 2))
    · exact Eventually.of_forall fun q =>
        (measurable_phase_integrand q.1 q.2 (cellCenter q.1 z)).aestronglyMeasurable
    · filter_upwards [hM, hNear] with q hq htq
      exact ae_of_all _ fun ξ => by
        rw [norm_phase_integrand]
        refine (amplitude_le hq (lt_trans (half_pos ht) htq) ξ).trans (Real.exp_le_exp.mpr ?_)
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ξ)
    · exact integrable_exp_neg_mul_sq (by positivity)
    · exact ae_of_all _ fun ξ => by
        have hp : Continuous (phase ξ) := by unfold phase; fun_prop
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_amplitude_joint ht ξ)).mul
          (hp.continuousAt.tendsto.comp hCenter)
  rw [gaussian_phase_integral ht] at hlim
  have heven : heatKernel t z = heatKernel t (x - y) := by
    rw [show z = -(x - y) by dsimp [z]; ring, heatKernel_neg]
  rw [heven] at hlim
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hlim
  rw [Complex.ofReal_re] at hreal
  apply hreal.congr'
  filter_upwards [hM] with q hq
  exact congrArg Complex.re (row_density_eq_integral hq q.2 ⌊z / q.1 + 1 / 2⌋).symm

/-- For nonnegative probability densities, pointwise convergence at a
fixed strictly positive limiting lag implies total variation convergence. -/
private theorem density_variation_tendsto {α : Type} [MeasurableSpace α]
    {μ : Measure α} {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {k : ι → α → ℝ} {f : α → ℝ} (hf : Integrable f μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hfMass : (∫ x, f x ∂μ) = 1)
    (hk : ∀ᶠ i in l, Integrable (k i) μ ∧ (∫ x, k i x ∂μ) = 1 ∧ ∀ x, 0 ≤ k i x)
    (hkm : ∀ᶠ i in l, Measurable (k i)) (hfm : Measurable f)
    (hPoint : ∀ᵐ x ∂μ, Tendsto (fun i => k i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, |k i x - f x| ∂μ) l (𝓝 0) := by
  let overlap (i : ι) (x : α) := min (k i x) (f x)
  have hi : ∀ᶠ i in l, Integrable (overlap i) μ := by
    filter_upwards [hk, hkm] with i h hm
    refine hf.mono' (hm.min hfm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖min (k i x) (f x)‖ ≤ f x
    rw [Real.norm_of_nonneg (le_min (h.2.2 x) (hf₀ x))]
    exact min_le_right _ _
  have hov : Tendsto (fun i => ∫ x, overlap i x ∂μ) l (𝓝 1) := by
    rw [← hfMass]
    apply tendsto_integral_filter_of_dominated_convergence f
      (hi.mono fun _ h => h.aestronglyMeasurable)
    · filter_upwards [hk] with i h
      exact ae_of_all _ fun x => by
        change ‖min (k i x) (f x)‖ ≤ f x
        rw [Real.norm_of_nonneg (le_min (h.2.2 x) (hf₀ x))]
        exact min_le_right _ _
    · exact hf
    · exact hPoint.mono fun x hx => by simpa only [overlap, min_self] using hx.min (tendsto_const_nhds (x := f x))
  have hEq : (fun i => 2 - 2 * ∫ x, overlap i x ∂μ) =ᶠ[l] fun i => ∫ x, |k i x - f x| ∂μ := by
    filter_upwards [hk, hi] with i h hkOver
    have he (x : α) : |k i x - f x| = k i x + f x - 2 * overlap i x := by
      change _ = k i x + f x - 2 * min (k i x) (f x)
      rcases le_total (k i x) (f x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    have hSum : Integrable (fun x => k i x + f x) μ := h.1.add hf
    simp_rw [he]
    rw [integral_sub hSum (hkOver.const_mul 2), integral_add h.1 hf,
      integral_const_mul, h.2.1, hfMass]
    norm_num
  have hlim' : Tendsto (fun i => 2 - 2 * ∫ x, overlap i x ∂μ) l (𝓝 0) := by
    simpa only [mul_one, sub_self] using (tendsto_const_nhds (x := (2 : ℝ))).sub (hov.const_mul 2)
  exact hlim'.congr' hEq

attribute [local irreducible] realCellRow SBM.SelectionLatticeMildKernel.spatialVariation

set_option maxHeartbeats 550000 in
/-- Total variation convergence persists at each positive limiting lag
when both the lattice mesh and lag vary. -/
theorem tendsto_spatialVariation_joint {t : ℝ} (ht : 0 < t) :
    Tendsto (fun p : ℝ × ℝ => SBM.SelectionLatticeMildKernel.spatialVariation p.1 p.2 0)
      ((𝓝[>] 0) ×ˢ 𝓝 t) (𝓝 0) := by
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 t
  let k (p : ℝ × ℝ) (y : ℝ) := realCellRow p.1 p.2 0 y
  let g (p : ℝ × ℝ) (y : ℝ) := heatKernel p.2 (0 - y)
  let f (y : ℝ) := heatKernel t (0 - y)
  have hFst : Tendsto Prod.fst l (𝓝[>] (0 : ℝ)) := tendsto_fst
  have hM : ∀ᶠ p in l, 0 < p.1 := hFst.eventually self_mem_nhdsWithin
  have hT : Tendsto Prod.snd l (𝓝 t) := tendsto_snd
  have hPos : ∀ᶠ p in l, 0 < p.2 := hT.eventually (Ioi_mem_nhds ht)
  have hf : Integrable f := integrable_heatKernel_sub ht 0
  have hfm : Measurable f :=
    ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).measurable
  have hk : ∀ᶠ p in l, Integrable (k p) ∧ (∫ y, k p y) = 1 ∧ ∀ y, 0 ≤ k p y := by
    filter_upwards [hM, hPos] with p hp hq
    have hMass := integrable_realCellRow hp hq 0
    refine ⟨hMass.1, hMass.2, fun y => ?_⟩
    change 0 ≤ realCellRow p.1 p.2 0 y
    rw [realCellRow_zero_eq_spatialRow hp hq y]
    exact SBM.SelectionLatticeMildKernel.spatialRow_nonneg hp p.2 0 y
  have hkm : ∀ᶠ p in l, Measurable (k p) := hM.mono fun p hp => by
    have harg : Measurable (fun y : ℝ => (p.2, y)) := measurable_const.prodMk measurable_id
    change Measurable (fun y => realCellRow p.1 p.2 0 y)
    simpa only [Function.comp_def] using
      (measurable_realCellRow (h := p.1) hp (0 : ℝ)).comp harg
  have hg : ∀ᶠ p in l, Integrable (g p) ∧ (∫ y, g p y) = 1 ∧ ∀ y, 0 ≤ g p y :=
    hPos.mono fun _ h => ⟨integrable_heatKernel_sub h 0, integral_heatKernel_sub h 0,
      fun _ => heatKernel_nonneg _ _⟩
  have hgm : ∀ᶠ p in l, Measurable (g p) := hPos.mono fun _ h =>
    ((continuous_heatKernel h).comp (continuous_const.sub continuous_id)).measurable
  have hfMass : (∫ x, f x) = 1 := integral_heatKernel_sub ht 0
  have hkT := density_variation_tendsto (l := l) (k := k) (f := f) (μ := volume) hf (fun x => heatKernel_nonneg t (0 - x))
    hfMass hk hkm hfm (ae_of_all _ fun y => tendsto_realCellRow_joint ht 0 y)
  have hHeat (y : ℝ) : ContinuousAt (fun r => heatKernel r (0 - y)) t := by
    have hDen : Continuous (fun r : ℝ => 2 * r) :=
      continuous_const.mul continuous_id
    have hExp : ContinuousAt (fun r : ℝ => Real.exp (-((0 - y) ^ 2) / (2 * r))) t :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div hDen.continuousAt (by positivity))
    have hCoeff : ContinuousAt (fun r : ℝ => (Real.sqrt (2 * Real.pi * r))⁻¹) t :=
      ((continuous_const.mul continuous_id).sqrt.continuousAt).inv₀
        (Real.sqrt_ne_zero'.mpr (by positivity))
    have hF := hCoeff.mul hExp
    apply hF.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact if_pos hr
  have hgT := density_variation_tendsto (l := l) (k := g) (f := f) (μ := volume) hf (fun x => heatKernel_nonneg t (0 - x))
    hfMass hg hgm hfm (ae_of_all _ fun y => (hHeat y).tendsto.comp hT)
  have hBound : ∀ᶠ p in l,
      SBM.SelectionLatticeMildKernel.spatialVariation p.1 p.2 0 ≤
        (∫ y, |k p y - f y|) + ∫ y, |g p y - f y| := by
    filter_upwards [hk, hg] with p hkp hgp
    have hi (x : ℝ → ℝ) (hx : Integrable x) :
        Integrable (fun y => |x y - f y|) := (hx.sub hf).abs
    unfold SBM.SelectionLatticeMildKernel.spatialVariation
    change (∫ y, |k p y - g p y|) ≤ _
    rw [← integral_add (hi _ hkp.1) (hi _ hgp.1)]
    exact integral_mono ((hkp.1.sub hgp.1).abs)
      ((hi _ hkp.1).add (hi _ hgp.1)) fun y => by
        change |k p y - g p y| ≤ |k p y - f y| + |g p y - f y|
        rw [abs_sub_comm (g p y)]
        exact abs_sub_le _ _ _
  exact squeeze_zero' (Eventually.of_forall fun p =>
    SBM.SelectionLatticeMildKernel.spatialVariation_nonneg p.1 p.2 0) hBound
    (by simpa only [add_zero] using hkT.add hgT)

/-- At lags bounded away from zero, the variation error vanishes
uniformly on every compact lag interval. -/
theorem eventually_spatialVariation_lt_uniform {δ T ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t ∈ Icc δ T,
      SBM.SelectionLatticeMildKernel.spatialVariation h t 0 < ε := by
  have h : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ 𝓝ˢ (Icc δ T),
      SBM.SelectionLatticeMildKernel.spatialVariation p.1 p.2 0 < ε :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall
    (l := 𝓝[>] (0 : ℝ))
    (s := {p : ℝ × ℝ | SBM.SelectionLatticeMildKernel.spatialVariation p.1 p.2 0 < ε})
    (K := Icc δ T) (fun t ht => (tendsto_spatialVariation_joint (hδ.trans_le ht.1)).eventually_lt_const hε)
  exact h.curry.mono fun _ hh => hh.self_of_nhdsSet

end SBM.SelectionLatticeHeatConvergence
