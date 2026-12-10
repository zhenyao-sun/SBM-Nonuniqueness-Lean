import SBM.AbsorptionClosedHeatRegularity
import SBM.TemperedMarginalMomentTightness

open Set MeasureTheory

namespace SBM

private noncomputable def boundedHeatSurface (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) : TemperedSurface where
  toFun p := heatFlow f p.1 p.2
  continuous_toFun := by
    let e : TemperedSurfaceDomain → ℝ × ℝ := fun p ↦ (p.1, p.2)
    have he : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hm : MapsTo e univ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      fun p _ ↦ ⟨p.1.property, mem_univ _⟩
    exact continuousOn_univ.mp ((continuousOn_heatFlow_closed hf hM).comp he.continuousOn hm)

private theorem boundedHeatSurface_growth (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    TemperedSurfaceUniformGrowth {boundedHeatSurface f hf hM} := by
  intro n k
  refine ⟨M, (abs_nonneg _).trans (hM 0), ?_⟩
  rintro _ rfl z _
  change Real.exp (-(1 / (k + 1 : ℝ)) * |z.2|) * |heatFlow f z.1 z.2| ≤ M
  have hμ : 0 ≤ (1 / (k + 1 : ℝ)) := by positivity
  have hexp : Real.exp (-(1 / (k + 1 : ℝ)) * |z.2|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans (by
    rw [one_mul]
    exact abs_heatFlow_le hf.measurable hM _ _)

/-- The deterministic initial-data evolution as a path in the same weighted
topology used for the stochastic convolution laws. -/
noncomputable def boundedHeatPath (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) : TemperedPathSpace :=
  (boundedHeatSurface_growth f hf hM).toPathSpace ⟨_, mem_singleton _⟩

@[simp] theorem eval_boundedHeatPath (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (z : TemperedSurfaceDomain) :
    (boundedHeatPath f hf hM).eval z = heatFlow f z.1 z.2 :=
  (boundedHeatSurface_growth f hf hM).eval_toPathSpace _ z

/-- The translated laws of the stochastic convolutions are tight for bounded
continuous initial data, including the archived tent. -/
theorem isTightMeasureSet_boundedHeatTranslate_of_archivedMarginalRectangleMoments {ι : Type*}
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {P : ι → Measure TemperedPathSpace} {p γ : ℝ}
    (hp : 8 < p) (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p)
    (hm : ArchivedMarginalRectangleMoments P p)
    (f : ℝ → ℝ) (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    IsTightMeasureSet (range fun i ↦ (P i).map (boundedHeatPath f hf hM).translate) :=
  isTightMeasureSet_translate_of_archivedMarginalRectangleMoments hp hγ hγp hm
    (boundedHeatPath f hf hM)

/-- The initial profile in the archived construction. -/
noncomputable def tentHeatPath : TemperedPathSpace :=
  boundedHeatPath tent continuous_tent fun x ↦ by
    rw [abs_of_nonneg (tent_nonneg x)]
    exact tent_le_one x

@[simp] theorem eval_tentHeatPath (z : TemperedSurfaceDomain) :
    tentHeatPath.eval z = heatFlow tent z.1 z.2 :=
  eval_boundedHeatPath _ _ _ _

end SBM
