import SBM.SelectionContinuousOptionalSampling
import SBM.SelectionLatticeNegativePartTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace SBM.SelectionLatticeScalarGrid

open MeasureTheory Filter Set
open scoped Topology ENNReal
open SBM.SelectionContinuousOptionalSampling SBM.SelectionLatticeNegativePart

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ}

private theorem smoothNeg_abs_sub_le {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |smoothNeg ε x - smoothNeg ε y| ≤ |x - y| := by
  have hb (r : ℝ) : |smoothSlope ε r| ≤ 1 := by
    have H := smoothSlope_bounds hε r
    rw [abs_of_nonpos H.2]
    linarith only [H.1]
  have H :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (univ : Set ℝ))
      (fun r _ => (hasDerivAt_smoothNeg hε r).hasDerivWithinAt)
      (fun r _ => by simpa only [Real.norm_eq_abs] using hb r)
      convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using H

/-- Stopped values of a continuous martingale converge in L¹ when the bounded
stopping levels eventually reach the observation time. The domination is
uniform integrability of conditional expectations at that fixed terminal time. -/
theorem stoppedValue_tendsto_L1_of_eventually_terminal
    {M : ℝ → Ω → ℝ} (hM : Martingale M F P) (hMc : ∀ ω, Continuous (fun t => M t ω))
    {τ : ℕ → Ω → ℝ} {T : ℝ} (hτ : ∀ n, IsStoppingTime F (τ n))
    (hb : ∀ n ω, τ n ω ≤ T)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) :
    Tendsto (fun n => eLpNorm (stoppedValue M (τ n) - M T) 1 P) atTop (𝓝 0) := by
  have hEq (n : ℕ) := stoppedValue_ae_eq_condExp hM hMc (hτ n) (hb n)
  have hUi : UniformIntegrable (fun n => stoppedValue M (τ n)) 1 P :=
    ((hM.integrable T).uniformIntegrable_condExp (fun n => (hτ n).measurableSpace_le)).ae_eq
      (fun n => (hEq n).symm)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => stoppedValue M (τ n) ω) atTop (𝓝 (M T ω)) := by
    filter_upwards [he] with ω H
    exact tendsto_const_nhds.congr' (H.mono fun n hn => by simp only [stoppedValue, hn])
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hUi.1
    (memLp_one_iff_integrable.mpr (hM.integrable T)) hUi.2.1 hlim

private theorem lipschitzTest_integrable (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hLip : ∀ x y, |φ x - φ y| ≤ |x - y|) {Y : Ω → ℝ} (hY : Integrable Y P) :
    Integrable (fun ω => φ (Y ω)) P := by
  refine (hY.abs.add (integrable_const |φ 0|)).mono'
    (hφ.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  calc
    _ = |φ (Y ω) - φ 0 + φ 0| := by rw [sub_add_cancel]
    _ ≤ |φ (Y ω) - φ 0| + |φ 0| := abs_add_le _ _
    _ ≤ _ := by simpa only [sub_zero] using add_le_add_right (hLip (Y ω) 0) |φ 0|

private theorem tendsto_test_integral_of_sum (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hLip : ∀ x y, |φ x - φ y| ≤ |x - y|) (v : Ω → ℝ) (hv : Integrable v P)
    (U V : ℕ → Ω → ℝ) (u w : Ω → ℝ)
    (hU : ∀ n, Integrable (U n) P) (hV : ∀ n, Integrable (V n) P)
    (hu : Integrable u P) (hw : Integrable w P)
    (hUl : Tendsto (fun n => ∫ ω, |U n ω - u ω| ∂P) atTop (𝓝 0))
    (hVl : Tendsto (fun n => ∫ ω, |V n ω - w ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, φ (v ω + U n ω + V n ω) ∂P) atTop
      (𝓝 (∫ ω, φ (v ω + u ω + w ω) ∂P)) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hb := (hUl.add hVl).eventually_lt_const (show (0 : ℝ) + 0 < η by simpa using hη)
  filter_upwards [hb] with n hn
  have i₁ : Integrable (fun ω => φ (v ω + U n ω + V n ω)) P :=
    lipschitzTest_integrable φ hφ hLip ((hv.add (hU n)).add (hV n))
  have i₂ : Integrable (fun ω => φ (v ω + u ω + w ω)) P :=
    lipschitzTest_integrable φ hφ hLip ((hv.add hu).add hw)
  have hU' := ((hU n).sub hu).abs
  have hV' := ((hV n).sub hw).abs
  have H : (∫ ω, |U n ω - u ω| + |V n ω - w ω| ∂P) =
      (∫ ω, |U n ω - u ω| ∂P) + ∫ ω, |V n ω - w ω| ∂P := integral_add hU' hV'
  rw [Real.dist_eq]
  have hSub : (∫ ω, φ (v ω + U n ω + V n ω) - φ (v ω + u ω + w ω) ∂P) =
      (∫ ω, φ (v ω + U n ω + V n ω) ∂P) -
        ∫ ω, φ (v ω + u ω + w ω) ∂P := integral_sub i₁ i₂
  rw [← hSub]
  rw [← H] at hn
  refine (abs_integral_le_integral_abs.trans
    (integral_mono (i₁.sub i₂).abs (hU'.add hV') fun ω => ?_)).trans_lt hn
  refine (hLip _ _).trans ?_
  have he : v ω + U n ω + V n ω - (v ω + u ω + w ω) = (U n ω - u ω) + (V n ω - w ω) := by ring
  rw [he]
  exact abs_add_le _ _

private theorem timePrimitive_measurable (b : ℝ → Ω → ℝ) (hb : Measurable (Function.uncurry b)) :
    Measurable (fun z : ℝ × Ω => ∫ r in Ioc 0 z.1, b r z.2) := by
  have hm : Measurable (fun z : (ℝ × Ω) × ℝ =>
      (Ioc 0 z.1.1).indicator (fun r => b r z.1.2) z.2) := by
    have hs : MeasurableSet {z : (ℝ × Ω) × ℝ | z.2 ∈ Ioc 0 z.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    exact (hb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hs
  have H := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert H using 1
  ext z
  simp only [integral_indicator measurableSet_Ioc]

omit [IsProbabilityMeasure P] in
private theorem tendsto_mean_abs_difference_of_dominated {J : ℕ → Ω → ℝ} {j D : Ω → ℝ}
    (hm : ∀ n, Measurable (J n)) (hjm : Measurable j)
    (hi : Integrable D P) (hJ : ∀ n, ∀ᵐ ω ∂P, |J n ω| ≤ D ω)
    (hj : ∀ᵐ ω ∂P, |j ω| ≤ D ω)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, J n ω = j ω) :
    Tendsto (fun n => ∫ ω, |J n ω - j ω| ∂P) atTop (𝓝 0) := by
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => |J n ω - j ω|) atTop (𝓝 0) := by
    filter_upwards [he] with ω H
    exact tendsto_const_nhds.congr' (H.mono fun n hn => by simp only [hn, sub_self, abs_zero])
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ‖|J n ω - j ω|‖ ≤ 2 * D ω := by
    filter_upwards [hJ n, hj] with ω ha hb
    rw [Real.norm_eq_abs, abs_abs, two_mul]
    exact (abs_sub _ _).trans (add_le_add ha hb)
  have H := tendsto_integral_of_dominated_convergence
    (F := fun n ω => |J n ω - j ω|) (f := fun _ => (0 : ℝ))
    (fun ω => 2 * D ω) (fun n => (continuous_abs.measurable.comp ((hm n).sub hjm)).aestronglyMeasurable)
    (hi.const_mul 2) hb hconv
  simpa only [integral_zero] using H

private theorem abs_timePrimitive_le {T r : ℝ} (hr : r ≤ T) (b : ℝ → ℝ)
    (hb : IntegrableOn b (Ioc 0 T)) :
    |∫ s in Ioc 0 r, b s| ≤ ∫ s in Ioc 0 T, |b s| := by
  have hs : Ioc 0 r ⊆ Ioc 0 T := Ioc_subset_Ioc_right hr
  calc
    _ ≤ ∫ s in Ioc 0 r, |b s| := abs_integral_le_integral_abs
    _ ≤ _ := setIntegral_mono_set (μ := volume) (f := fun s => |b s|) hb.abs
      (Eventually.of_forall fun _ => abs_nonneg _) hs.eventuallyLE

private noncomputable def primitiveAt (b : ℝ → Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 r, b s ω

private theorem clipped_primitive_L1 {T : ℝ} (b : ℝ → Ω → ℝ)
    (hb : Measurable (Function.uncurry b))
    (hB : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (τ : ℕ → Ω → ℝ) (hτm : ∀ n, Measurable (τ n)) (hτb : ∀ n ω, τ n ω ≤ T)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) :
    (∀ n, Integrable (fun ω => primitiveAt b (τ n ω) ω) P) ∧ Integrable (primitiveAt b T) P ∧
      Tendsto (fun n => ∫ ω, |primitiveAt b (τ n ω) ω - primitiveAt b T ω| ∂P) atTop (𝓝 0) := by
  let B (ω : Ω) := ∫ s in Ioc 0 T, |b s ω|
  have hBi : Integrable B P := hB.abs.integral_prod_left
  have hJm : Measurable (Function.uncurry (primitiveAt b)) := timePrimitive_measurable b hb
  have hm (n : ℕ) : Measurable (fun ω => primitiveAt b (τ n ω) ω) := by
    have hPair : Measurable (fun ω : Ω => (τ n ω, ω)) := (hτm n).prodMk measurable_id
    simpa only [Function.comp_apply, Function.uncurry] using hJm.comp hPair
  have hmT : Measurable (primitiveAt b T) := by
    have hPair : Measurable (fun ω : Ω => (T, ω)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_apply, Function.uncurry] using hJm.comp hPair
  have hSlice : ∀ᵐ ω ∂P, IntegrableOn (fun r => b r ω) (Ioc 0 T) := hB.prod_right_ae
  have hBound : ∀ᵐ ω ∂P, ∀ r ≤ T, |primitiveAt b r ω| ≤ B ω :=
    hSlice.mono fun ω H r hr => abs_timePrimitive_le hr (fun s => b s ω) H
  have hDom (n : ℕ) : ∀ᵐ ω ∂P, |primitiveAt b (τ n ω) ω| ≤ B ω :=
    hBound.mono fun ω H => H _ (hτb n ω)
  have hDomT : ∀ᵐ ω ∂P, |primitiveAt b T ω| ≤ B ω := hBound.mono fun ω H => H _ le_rfl
  have hInt (n : ℕ) : Integrable (fun ω => primitiveAt b (τ n ω) ω) P := by
    exact hBi.mono' (hm n).aestronglyMeasurable
      ((hDom n).mono fun ω hω => by simpa only [Real.norm_eq_abs] using hω)
  have hIntT : Integrable (primitiveAt b T) P := hB.integral_prod_left
  have heJ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, primitiveAt b (τ n ω) ω = primitiveAt b T ω :=
    he.mono fun ω H => H.mono fun n hn => congrArg (fun r => primitiveAt b r ω) hn
  exact ⟨hInt, hIntT, tendsto_mean_abs_difference_of_dominated hm hmT hBi hDom hDomT heJ⟩

private theorem stopped_martingale_abs_mean_tendsto {M : ℝ → Ω → ℝ}
    (hM : Martingale M F P) (hMc : ∀ ω, Continuous (fun t => M t ω))
    {τ : ℕ → Ω → ℝ} {T : ℝ} (hτ : ∀ n, IsStoppingTime F (τ n))
    (hb : ∀ n ω, τ n ω ≤ T) (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) :
    (∀ n, Integrable (stoppedValue M (τ n)) P) ∧
    Tendsto (fun n => ∫ ω, |stoppedValue M (τ n) ω - M T ω| ∂P) atTop (𝓝 0) := by
  have hI (n : ℕ) : Integrable (stoppedValue M (τ n)) P :=
    integrable_condExp.congr (stoppedValue_ae_eq_condExp hM hMc (hτ n) (hb n)).symm
  refine ⟨hI, ?_⟩
  have H := stoppedValue_tendsto_L1_of_eventually_terminal hM hMc hτ hb he
  have hb' (n : ℕ) : (∫ ω, |stoppedValue M (τ n) ω - M T ω| ∂P) =
      (eLpNorm (stoppedValue M (τ n) - M T) 1 P).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      integral_norm_eq_lintegral_enorm ((hI n).sub (hM.integrable T)).aestronglyMeasurable
  have H' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
  rw [ENNReal.toReal_zero] at H'
  exact H'.congr (fun n => (hb' n).symm)

private theorem integral_cut_tendsto {T : ℝ} (R : ℝ × Ω → ℝ) (hRm : Measurable R)
    (hi : Integrable R ((volume.restrict (Ioc 0 T)).prod P))
    (τ : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (τ n))
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) :
    Tendsto (fun n => ∫ r in Ioc 0 T, ∫ ω, (Ici r).indicator (fun _ => R (r, ω)) (τ n ω) ∂P)
      atTop (𝓝 (∫ r in Ioc 0 T, ∫ ω, R (r, ω) ∂P)) := by
  let μ := volume.restrict (Ioc 0 T)
  let Rn (n : ℕ) (z : ℝ × Ω) := {z : ℝ × Ω | z.1 ≤ τ n z.2}.indicator R z
  have hRnM (n : ℕ) : Measurable (Rn n) :=
    hRm.indicator (measurableSet_le measurable_fst ((hm n).comp measurable_snd))
  have hRnB (n : ℕ) : ∀ᵐ z ∂μ.prod P, ‖Rn n z‖ ≤ |R z| := Eventually.of_forall fun z => by
    by_cases h : z.1 ≤ τ n z.2 <;> simp [Rn, h, Real.norm_eq_abs]
  have hRnI (n : ℕ) : Integrable (Rn n) (μ.prod P) :=
    hi.abs.mono' (hRnM n).aestronglyMeasurable (hRnB n)
  have hlim : Tendsto (fun n => ∫ z, Rn n z ∂μ.prod P) atTop (𝓝 (∫ z, R z ∂μ.prod P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |R z|)
      (fun n => (hRnM n).aestronglyMeasurable) hi.abs hRnB ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae he] with z hz he'
    exact tendsto_const_nhds.congr' (he'.mono fun n hn => by simp [Rn, hn, hz.2])
  rw [integral_prod _ hi] at hlim
  refine hlim.congr fun n => ?_
  rw [integral_prod _ (hRnI n)]
  simp only [μ, Rn, indicator, mem_setOf_eq, mem_Ici]

/-- Remove stopping in the expected test identity by first-moment drift
domination and uniform integrability of stopped martingale values. -/
theorem expected_test_of_stopped {T : ℝ} (hT : 0 ≤ T)
    (φ slope curvature : ℝ → ℝ) (hφ : Measurable φ)
    (hLip : ∀ x y, |φ x - φ y| ≤ |x - y|)
    {v : Ω → ℝ} (hv : Integrable v P)
    (X M b a : ℝ → Ω → ℝ)
    (hM : Martingale M F P) (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hB : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hb : Measurable (Function.uncurry b))
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X t ω = v ω + M t ω + (∫ r in Ioc 0 t, b r ω))
    (hRate : Integrable
      (fun z : ℝ × Ω => slope (X z.1 z.2) * b z.1 z.2 +
        curvature (X z.1 z.2) * a z.1 z.2 / 2)
      ((volume.restrict (Ioc 0 T)).prod P))
    (hRateM : Measurable (fun z : ℝ × Ω => slope (X z.1 z.2) * b z.1 z.2 +
        curvature (X z.1 z.2) * a z.1 z.2 / 2))
    (τ : ℕ → Ω → ℝ) (hτ : ∀ n, IsStoppingTime F (τ n))
    (hbτ : ∀ n ω, τ n ω ∈ Icc 0 T) (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T)
    (hTest : ∀ n, (∫ ω, φ (X (τ n ω) ω) ∂P) = (∫ ω, φ (v ω) ∂P) +
      ∫ s in Ioc 0 T, ∫ ω, (Ici s).indicator
        (fun _ => slope (X s ω) * b s ω +
          curvature (X s ω) * a s ω / 2) (τ n ω) ∂P) :
    (∫ ω, φ (X T ω) ∂P) = (∫ ω, φ (v ω) ∂P) +
      ∫ s in Ioc 0 T, ∫ ω, slope (X s ω) * b s ω +
        curvature (X s ω) * a s ω / 2 ∂P := by
  let J (r : ℝ) (ω : Ω) := ∫ s in Ioc 0 r, b s ω
  let R (z : ℝ × Ω) := slope (X z.1 z.2) * b z.1 z.2 +
    curvature (X z.1 z.2) * a z.1 z.2 / 2
  have hτm (n : ℕ) : Measurable (τ n) := (hτ n).measurable.mono (hτ n).measurableSpace_le le_rfl
  obtain ⟨hJi, hJT, hJl⟩ := clipped_primitive_L1 b hb hB τ hτm (fun n ω => (hbτ n ω).2) he
  obtain ⟨hMi, hMl⟩ := stopped_martingale_abs_mean_tendsto hM hMc hτ (fun n ω => (hbτ n ω).2) he
  have hlim := tendsto_test_integral_of_sum φ hφ hLip v hv (fun n => stoppedValue M (τ n))
    (fun n ω => J (τ n ω) ω) (M T) (J T) hMi hJi (hM.integrable T) hJT hMl hJl
  have hlimX : Tendsto (fun n => ∫ ω, φ (X (τ n ω) ω) ∂P) atTop
      (𝓝 (∫ ω, φ (X T ω) ∂P)) := by
    have hT' : (∫ ω, φ (v ω + M T ω + J T ω) ∂P) = ∫ ω, φ (X T ω) ∂P :=
      integral_congr_ae (hI.mono fun ω H => congrArg _ (H T ⟨hT, le_rfl⟩).symm)
    rw [hT'] at hlim
    exact hlim.congr fun n => integral_congr_ae
      (hI.mono fun ω H => congrArg _ (H _ (hbτ n ω)).symm)
  have hlimR := integral_cut_tendsto R hRateM hRate τ hτm he
  have H := (hlimR.const_add ((∫ ω, φ (v ω) ∂P))).congr (fun n => (hTest n).symm)
  exact tendsto_nhds_unique hlimX H

/-- Remove stopping in the expected test identity by first-moment drift
domination and uniform integrability of stopped martingale values. -/
theorem expected_smoothNeg_of_stopped {T ε : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) {v : ℝ}
    (X M b a : ℝ → Ω → ℝ)
    (hM : Martingale M F P) (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hB : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hb : Measurable (Function.uncurry b))
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X t ω = v + M t ω + (∫ r in Ioc 0 t, b r ω))
    (hRate : Integrable
      (fun z : ℝ × Ω => smoothSlope ε (X z.1 z.2) * b z.1 z.2 +
        smoothCurvature ε (X z.1 z.2) * a z.1 z.2 / 2)
      ((volume.restrict (Ioc 0 T)).prod P))
    (hRateM : Measurable (fun z : ℝ × Ω => smoothSlope ε (X z.1 z.2) * b z.1 z.2 +
        smoothCurvature ε (X z.1 z.2) * a z.1 z.2 / 2))
    (τ : ℕ → Ω → ℝ) (hτ : ∀ n, IsStoppingTime F (τ n))
    (hbτ : ∀ n ω, τ n ω ∈ Icc 0 T) (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T)
    (hTest : ∀ n, (∫ ω, smoothNeg ε (X (τ n ω) ω) ∂P) = smoothNeg ε v +
      ∫ s in Ioc 0 T, ∫ ω, (Ici s).indicator
        (fun _ => smoothSlope ε (X s ω) * b s ω +
          smoothCurvature ε (X s ω) * a s ω / 2) (τ n ω) ∂P) :
    (∫ ω, smoothNeg ε (X T ω) ∂P) = smoothNeg ε v +
      ∫ s in Ioc 0 T, ∫ ω, smoothSlope ε (X s ω) * b s ω +
        smoothCurvature ε (X s ω) * a s ω / 2 ∂P := by
  have hφ : Measurable (smoothNeg ε) := (continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_smoothNeg hε x).continuousAt)).measurable
  simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
    expected_test_of_stopped hT (smoothNeg ε) (smoothSlope ε) (smoothCurvature ε)
      hφ (smoothNeg_abs_sub_le hε) (v := fun _ => v) (integrable_const v) X M b a hM hMc hB hb
      hI hRate hRateM τ hτ hbτ he (by
        simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hTest)

end SBM.SelectionLatticeScalarGrid
