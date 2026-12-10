import SBM.PointSourcePhysicalCompactLowerTransfer

open MeasureTheory Set

namespace SBM

/-- Free heat domination for the finite-source kernel over any
nonnegative start, conditional on the bridge's ordered moments. -/
theorem finitePointSourceKilledHeatKernel_le_free_of_bridgeMoments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → ℝ → ℝ) {q a s x y : ℝ} (ha : 0 ≤ a) (has : a < s)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    (hMoment : HeatBridgeOrderedMoments μ γ (-v) a s y x) :
    finitePointSourceKilledHeatKernel v a s y x ≤ heatKernel (s - a) (x - y) := by
  let c (ω : Ω) := ∫ r in a..s, (-v) (r, γ ω r)
  have hc (ω : Ω) : c ω ≤ 0 := by
    unfold c
    rw [intervalIntegral.integral_of_le has.le]
    exact setIntegral_nonpos measurableSet_Ioc fun r hr => neg_nonpos.mpr (hv.2.1 r (ha.trans_lt hr.1) _).1
  have he (ω : Ω) : Real.exp (c ω) ≤ 1 := Real.exp_le_one_iff.mpr (hc ω)
  have hi : Integrable (fun ω => Real.exp (c ω)) μ :=
    (integrable_const (1 : ℝ)).mono' hMoment.measurable_cost.exp.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact he ω)
  obtain ⟨M, hM⟩ := hMoment.bounded_cost
  rw [finitePointSourceKilledHeatKernel,
    pointMassHeatSeries_eq_pathWeight_of_moments μ _ has y x hMoment.measurable_cost hM hMoment.moment]
  conv_rhs => rw [← mul_one (heatKernel (s - a) (x - y))]
  apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
  change (∫ ω, Real.exp (c ω) ∂μ) ≤ 1
  simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
    integral_mono hi (integrable_const (1 : ℝ)) he

/-- On the initial slab up to the inverse-square strength time, the
finite kernel preserves a uniform positive fraction of free heat
whenever the bridge law realizes its ordered moments. -/
theorem finitePointSourceKilledHeatKernel_early_lower_of_bridgeMoments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → ℝ → ℝ) (hγ : ∀ ω, Measurable (γ ω))
    {q x y : ℝ} (hq : 0 < q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    (hMoment : HeatBridgeOrderedMoments μ γ (-v) 0 ((q ^ 2)⁻¹) y x) :
    Real.exp (-(2 / Real.sqrt (2 * Real.pi))) * heatKernel ((q ^ 2)⁻¹) (x - y) ≤
      finitePointSourceKilledHeatKernel v 0 ((q ^ 2)⁻¹) y x := by
  let t := (q ^ 2)⁻¹
  have ht : 0 < t := inv_pos.mpr (sq_pos_of_pos hq)
  obtain ⟨M, hM⟩ := hMoment.bounded_cost
  rw [finitePointSourceKilledHeatKernel,
    pointMassHeatSeries_eq_pathWeight_of_moments μ _ ht y x hMoment.measurable_cost hM hMoment.moment,
    mul_comm (Real.exp _) (heatKernel _ _)]
  simp only [sub_zero]
  apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
  let cost (ω : Ω) : ℝ := ∫ r in Ioo 0 t, v (r, γ ω r)
  have hc (ω : Ω) : (∫ r in 0..t, (-v) (r, γ ω r)) = -cost ω := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    simp [cost, integral_neg]
  have hm : Measurable cost := by
    convert hMoment.measurable_cost.neg using 1
    funext ω
    rw [hc, neg_neg]
  have hp (ω : Ω) : 0 ≤ cost ω :=
    setIntegral_nonneg measurableSet_Ioo fun r hr => (hv.2.1 r hr.1 _).1
  have hcost (ω : Ω) : cost ω ≤ 2 / Real.sqrt (2 * Real.pi) := by
    obtain ⟨b, hi, hb, hB⟩ := hv.exists_early_potential_majorant hq
    have hs : IntegrableOn (fun r => v (r, γ ω r)) (Ioo 0 t) := by
      refine hi.mono' (hv.1.comp (measurable_id.prodMk (hγ ω))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
      rw [Real.norm_of_nonneg (hv.2.1 r hr.1 _).1]
      exact hb r hr _
    exact (setIntegral_mono_on hs hi measurableSet_Ioo
      (fun r hr => hb r hr _)).trans_eq hB
  refine (exp_neg_le_integral_exp_neg_cost μ hm hp hcost).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ (fun ω => congrArg Real.exp (hc ω).symm))

end SBM
