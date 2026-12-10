import SBM.MeasurableProposalSampler
import SBM.SelectionSampler

open MeasureTheory Set Filter Finset
open scoped ENNReal

namespace SBM.SelectionSampler

open SBM.SelectionLimit SBM.SelectionPacking

variable {S : Type*} [MeasurableSpace S]

/-- The inverse for a measurable field row has its exact spatial
subprobability on successful uniforms, just as for continuous profiles. -/
theorem ProposalParameters.map_rowProposalCenter (p : ProposalParameters)
    (v : S → ℝ → ℝ) (hv : Measurable (Function.uncurry v)) (s : S) :
    Measure.map (fun u => generalizedInverse (fun a => p.rowCDF (v a)) (s, u))
      (standardUniform.restrict (Ioc 0 (p.rowCDF (v s) 1))) =
      spatialWindow.withDensity (fun x => ENNReal.ofReal (p.rowDensity (v s) x)) := by
  have hVm (a : S) : Measurable (v a) :=
    hv.comp (measurable_const.prodMk measurable_id)
  have hdm : Measurable (p.rowDensity (v s)) :=
    (measurable_rowProposalDensity (v := v) p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen
      p.strength p.exponent hv).comp (measurable_const.prodMk measurable_id)
  have ⟨hD₀, hDI, hDm⟩ := rowProposalDensity_subprobability p.depth p.mesh p.gaussianWeight
    p.lowerScreen p.upperScreen p.strength_pos p.exponent (v s) (hVm s)
  change (∀ x, 0 ≤ p.rowDensity (v s) x) at hD₀
  change Integrable (p.rowDensity (v s)) spatialWindow at hDI
  change (∫ x, p.rowDensity (v s) x ∂spatialWindow) ≤ 1 at hDm
  have hWindow : ∀ᵐ x ∂spatialWindow, x ∈ Icc (-1 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hAll (t : ℝ) : p.rowCDF (v s) t ≤ p.rowCDF (v s) 1 := by
    by_cases ht : t ≤ 1
    · exact p.rowCDF_mono (hVm s) ht
    · apply le_of_eq
      unfold ProposalParameters.rowCDF
      have hset (r : ℝ) (hr : 1 ≤ r) : ∫ x in Iic r, p.rowDensity (v s) x ∂spatialWindow =
          ∫ x, p.rowDensity (v s) x ∂spatialWindow := by
        rw [← integral_indicator measurableSet_Iic]
        apply integral_congr_ae
        filter_upwards [hWindow] with x hx
        exact indicator_of_mem (show x ∈ Iic r from hx.2.trans hr) _
      rw [hset t (le_of_not_ge ht), hset 1 le_rfl]
  have hOne : p.rowCDF (v s) 1 ≤ 1 := by
    unfold ProposalParameters.rowCDF
    rw [← integral_indicator measurableSet_Iic]
    exact (integral_congr_ae (hWindow.mono
      fun x hx => indicator_of_mem (show x ∈ Iic (1 : ℝ) from hx.2)
        (p.rowDensity (v s)))).trans_le hDm
  have hFinite : IsFiniteMeasure
      (spatialWindow.withDensity (fun x => ENNReal.ofReal (p.rowDensity (v s) x))) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hDI (ae_of_all _ hD₀)]
    exact ENNReal.ofReal_le_one.mpr hDm
  letI := hFinite
  apply Measure.ext_of_Iic
  intro t
  rw [withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hDI.integrableOn (ae_of_all _ hD₀)]
  exact map_inverse_restrict_Iic (fun a => p.rowCDF_continuous (hVm a))
    (fun a => p.rowCDF_mono (hVm a)) (fun a _ ht => p.rowCDF_left (v a) ht)
    (p.rowCDF_measurable_sections hv) s hOne t (hAll t)

private theorem ae_pos_of_scaled_screen {Q : Measure ℝ} {z b : ℝ → ℝ}
    (hm : Measurable (fun x => ENNReal.ofReal (b x * z x))) (hn : ∀ x, 0 ≤ z x) :
    ∀ᵐ x ∂Q.withDensity (fun y => ENNReal.ofReal (b y * z y)), 0 < z x := by
  refine (ae_withDensity_iff hm).2 (ae_of_all _ fun x hx => ?_)
  rcases (hn x).eq_or_lt with hz | hp
  · exact False.elim (hx (by rw [← hz, mul_zero, ENNReal.ofReal_zero]))
  · exact hp

private theorem ae_screen_of_map {Q R : Measure ℝ} {x K : ℝ → ℝ}
    (hx : Measurable x) (hK : Measurable K) (hMap : Q.map x = R)
    (hPos : ∀ᵐ y ∂R, 0 < K y) : ∀ᵐ u ∂Q, 0 < K (x u) := by
  have hPosMap : ∀ᵐ y ∂Q.map x, 0 < K y := hMap.symm ▸ hPos
  exact (ae_map_iff hx.aemeasurable (measurableSet_lt measurable_const hK)).mp hPosMap

attribute [local irreducible] rowScreen

/-- Conditional on the row, a successful sampled center lies where
the actual soft screening factor is positive, almost surely. -/
theorem ProposalParameters.rowScreen_ae_pos_of_successful_uniform (p : ProposalParameters)
    (v : S → ℝ → ℝ) (hv : Measurable (Function.uncurry v)) (s : S) :
    ∀ᵐ u ∂standardUniform, (s,u) ∈ inverseDomain (fun a => p.rowCDF (v a)) →
      0 < rowScreen p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen
        (v s) (generalizedInverse (fun a => p.rowCDF (v a)) (s,u)) := by
  let A := Ioc 0 (p.rowCDF (v s) 1)
  let x (u : ℝ) := generalizedInverse (fun a => p.rowCDF (v a)) (s,u)
  let K := rowScreen p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen (v s)
  let b (y : ℝ) := rowBaseDensity p.strength p.exponent (v s) y /
    (1 + ∫ z in Icc (-1 : ℝ) 1, rowBaseDensity p.strength p.exponent (v s) z)
  let d := fun y => ENNReal.ofReal (b y * K y)
  have hVm (a : S) : Measurable (v a) := hv.comp (measurable_const.prodMk measurable_id)
  have hEmb : Measurable (fun y : ℝ => (s,y)) := measurable_const.prodMk measurable_id
  have hKjoint := measurable_rowScreen (v := v) p.depth p.mesh p.gaussianWeight
    p.lowerScreen p.upperScreen hv
  have hK : Measurable K := by
    change Measurable (fun y => rowScreen p.depth p.mesh p.gaussianWeight
      p.lowerScreen p.upperScreen (v s) y)
    simpa only [Function.comp_apply] using hKjoint.comp hEmb
  have hxJoint := generalizedInverse_measurable (F := fun a => p.rowCDF (v a))
    (fun a => p.rowCDF_continuous (hVm a)) (fun a => p.rowCDF_mono (hVm a))
    (fun a _ ht => p.rowCDF_left (v a) ht) (p.rowCDF_measurable_sections hv)
  have hx : Measurable x := hxJoint.comp hEmb
  have hMap : (standardUniform.restrict A).map x = spatialWindow.withDensity d :=
    p.map_rowProposalCenter v hv s
  have hDensity : Measurable d :=
    ((measurable_rowProposalDensity (v := v) p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen
      p.strength p.exponent hv).comp hEmb).ennreal_ofReal
  have hPos : ∀ᵐ y ∂spatialWindow.withDensity d, 0 < K y :=
    ae_pos_of_scaled_screen (z := K) (b := b) hDensity
      (fun y => (rowScreen_bounds p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen (v s) y).1)
  change ∀ᵐ u ∂standardUniform, u ∈ A → 0 < K (x u)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hQ : ∀ᵐ u ∂standardUniform.restrict A, 0 < K (x u) :=
    ae_screen_of_map hx hK hMap hPos
  exact (ae_restrict_iff' hA).mp hQ

/-- Independent uniform sampling preserves positivity of the soft screen
on the whole probability space, including a random measurable field row. -/
theorem ProposalParameters.rowScreen_ae_pos_of_product (p : ProposalParameters)
    (v : S → ℝ → ℝ) (hv : Measurable (Function.uncurry v))
    (Q : Measure S) [SigmaFinite Q] :
    ∀ᵐ z ∂Q.prod standardUniform, z ∈ inverseDomain (fun a => p.rowCDF (v a)) →
      0 < rowScreen p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen
        (v z.1) (generalizedInverse (fun a => p.rowCDF (v a)) z) := by
  have hVm (a : S) : Measurable (v a) :=
    hv.comp (measurable_const.prodMk measurable_id)
  have hx := generalizedInverse_measurable
    (fun a => p.rowCDF_continuous (hVm a)) (fun a => p.rowCDF_mono (hVm a))
    (fun a _ ht => p.rowCDF_left (v a) ht) (p.rowCDF_measurable_sections hv)
  have hDomain := inverseDomain_measurable (p.rowCDF_measurable_sections hv)
  have hK := (measurable_rowScreen (v := v) p.depth p.mesh p.gaussianWeight p.lowerScreen
    p.upperScreen hv).comp (measurable_fst.prodMk hx)
  have hGood : MeasurableSet {z : S × ℝ | z ∈ inverseDomain (fun a => p.rowCDF (v a)) →
      0 < rowScreen p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen
        (v z.1) (generalizedInverse (fun a => p.rowCDF (v a)) z)} := by
    simpa only [Set.union_def, Set.compl_setOf, Set.mem_setOf_eq, imp_iff_not_or] using
      hDomain.compl.union (measurableSet_lt (measurable_const (a := (0 : ℝ))) hK)
  exact (Measure.ae_prod_iff_ae_ae hGood).2
    (ae_of_all Q (p.rowScreen_ae_pos_of_successful_uniform v hv))

/-- The three archived screening inequalities follow from positivity
of the soft mask at any proposed center. -/
theorem rowScreen_bounds_of_pos {N : ℕ} {m b c C x : ℝ} {v : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 < c) (hC : 0 < C) (h : 0 < rowScreen N m b c C v x) :
    c * m < rowLocalMass m v x ∧ rowGaussianAverage b m v x < C ∧
      ∀ k ≤ N, (∑ j ∈ range (k + 1), rowGaussianAverage b (dyadicRadius j) v x) < C * ((k : ℝ) + 1) := by
  have hClip {a : ℝ} (ha : 0 < clip a) : 0 < a := by
    unfold clip at ha
    exact (lt_min_iff.mp ((lt_max_iff.mp ha).resolve_left (lt_irrefl _))).1
  have hClip₀ (a : ℝ) : 0 ≤ clip a := le_max_left _ _
  unfold rowScreen at h
  obtain ⟨h12, h3⟩ := (mul_pos_iff.mp h).resolve_right
    (fun hn => (not_lt_of_ge (mul_nonneg (hClip₀ _) (hClip₀ _))) hn.1)
  obtain ⟨h₁, h₂⟩ := (mul_pos_iff.mp h12).resolve_right
    (fun hn => (not_lt_of_ge (hClip₀ _)) hn.1)
  refine ⟨?_, ?_, ?_⟩
  · have hh : 1 < rowLocalMass m v x / (c * m) := by linarith only [hClip h₁]
    simpa only [one_mul] using (lt_div_iff₀ (mul_pos hc hm)).mp hh
  · have h' : 2 * rowGaussianAverage b m v x < 2 * C :=
      (div_lt_iff₀ hC).mp (by linarith only [hClip h₂])
    linarith
  · intro k hk
    have hMem : k ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
    have hkpos : 0 < clip (2 - 2 * (∑ j ∈ range (k + 1), rowGaussianAverage b (dyadicRadius j) v x) /
        (C * ((k : ℝ) + 1))) := by
      by_contra! hbad
      have hw := le_antisymm hbad (hClip₀ _)
      exact h3.ne' (Finset.prod_eq_zero hMem hw)
    have h' := (div_lt_iff₀ (mul_pos hC (by positivity : (0 : ℝ) < (k : ℝ) + 1))).mp
      (show 2 * (∑ j ∈ range (k + 1), rowGaussianAverage b (dyadicRadius j) v x) /
          (C * ((k : ℝ) + 1)) < 2 by linarith only [hClip hkpos])
    linarith

end SBM.SelectionSampler
