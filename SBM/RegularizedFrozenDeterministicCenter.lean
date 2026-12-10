import SBM.RegularizedFrozenReplayMass
import SBM.RegularizedFrozenSourceHeat
import SBM.PointMassHeatRestart
import SBM.HeatFlowMass

open MeasureTheory Set Filter

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- After the source is frozen, the regularized mild field's deterministic
center is the heat flow of its signed integrable center at the cutoff.
This preserves the whole earlier forcing term. -/
theorem deterministic_center_after_freeze
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    (b : Field Ω) (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreeze : ∀ ω r x, a < r → b ω r x = 0) :
    let d (ω : Ω) (t x : ℝ) := heatFlow f t x + driftConvolution b ω t x
    ∀ᵐ ω ∂P, Integrable (d ω a) ∧
      ∀ t ≥ a, ∀ x, d ω t x = heatFlow (d ω a) (t - a) x := by
  intro d
  have hbM := hb.mono F.predictable_le le_rfl
  have hDi := integrable_driftConvolution_spatial (t := a) hbM hbI
  filter_upwards [hbI.prod_right_ae, hDi.prod_right_ae] with ω hbi hdi
  let p := heatFlow f a
  let q := driftConvolution b ω a
  have hp : Integrable p := integrable_heatFlow_L1 hfI a
  have hq : Integrable q := hdi
  refine ⟨hp.add hq, fun t ht x => ?_⟩
  rcases ht.eq_or_lt with rfl | ht'
  · simp [heatFlow]
  have hl := sub_pos.mpr ht'
  have hbω : Measurable (fun p : SpaceTime => b ω p.1 p.2) := hbM.comp (measurable_const.prodMk measurable_id)
  have hCut : ∀ᵐ p : SpaceTime ∂intensity, a ≤ p.1 → b ω p.1 p.2 = 0 := by
    filter_upwards [ae_time_ne a] with y hy h
    exact hFreeze ω y.1 y.2 (lt_of_le_of_ne h (Ne.symm hy))
  have hFree : heatFlow p (t - a) x = heatFlow f t x := by
    unfold p
    rw [heatFlow_semigroup_integrable hfI hf hl ha, sub_add_cancel]
  have hSource : heatFlow q (t - a) x = driftConvolution b ω t x :=
    heatFlow_frozen_driftConvolution b ω ht' x hbω hbi hCut
  have hK : Measurable (fun y => heatKernel (t - a) (x - y)) :=
    (continuous_heatKernel hl).measurable.comp (measurable_const.sub measurable_id)
  have hKB (y : ℝ) : ‖heatKernel (t - a) (x - y)‖ ≤ heatKernel (t - a) 0 := by
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero hl _
  have hLp : Integrable (fun y => heatKernel (t - a) (x - y) * p y) :=
    hp.bdd_mul hK.aestronglyMeasurable ⟨_, hKB⟩
  have hLq : Integrable (fun y => heatKernel (t - a) (x - y) * q y) :=
    hq.bdd_mul hK.aestronglyMeasurable ⟨_, hKB⟩
  have hAdd : heatFlow (d ω a) (t - a) x = heatFlow p (t - a) x + heatFlow q (t - a) x := by
    simp only [heatFlow, if_pos hl]
    change (∫ y, heatKernel (t - a) (x - y) * (p y + q y)) =
      (∫ y, heatKernel (t - a) (x - y) * p y) + ∫ y, heatKernel (t - a) (x - y) * q y
    simp only [mul_add, integral_add hLp hLq]
  rw [hAdd, hFree, hSource]

end SBM
