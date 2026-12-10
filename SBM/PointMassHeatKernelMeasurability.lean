import SBM.PointMassHeatRestart
import SBM.NonstationaryPointMassHeatSeries

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- Joint measurability in terminal time and both endpoints of every
time-ordered physical heat insertion. -/
theorem measurable_pointMassHeatTerm_joint {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    (a : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ => pointMassHeatTerm A a p.2.2 n p.1 p.2.1) := by
  induction n with
  | zero =>
    exact measurable_heatKernel_parameters.comp
      ((measurable_fst.sub_const a).prodMk (measurable_snd.fst.sub measurable_snd.snd))
  | succ n ih =>
    let L (p : ((ℝ × ℝ × ℝ) × ℝ) × ℝ) :=
      heatKernel (p.1.1.1 - p.1.2) (p.1.1.2.1 - p.2) *
        (A (p.1.2, p.2) * pointMassHeatTerm A a p.1.1.2.2 n p.1.2 p.2)
    have hmL : Measurable L :=
      (measurable_heatKernel_parameters.comp
        ((measurable_fst.fst.fst.sub measurable_fst.snd).prodMk
          (measurable_fst.fst.snd.fst.sub measurable_snd))).mul
        ((hA.comp (measurable_fst.snd.prodMk measurable_snd)).mul
          (ih.comp (measurable_fst.snd.prodMk
            (measurable_snd.prodMk measurable_fst.fst.snd.snd))))
    let G (p : (ℝ × ℝ × ℝ) × ℝ) := ∫ z, L (p, z)
    have hmG : Measurable G := hmL.stronglyMeasurable.integral_prod_right'.measurable
    have heq (p : ℝ × ℝ × ℝ) :
        pointMassHeatTerm A a p.2.2 (n + 1) p.1 p.2.1 =
          ∫ r, if r ∈ Ioo a p.1 then G (p, r) else 0 := by
      rw [pointMassHeatTerm, heatDuhamel]
      calc
        _ = ∫ r in Ioo a p.1, G (p, r) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
        _ = _ := by
          simpa only [Set.indicator] using (integral_indicator (μ := volume)
            (f := fun r => G (p, r)) (measurableSet_Ioo (a := a) (b := p.1))).symm
    simp_rw [heq]
    have hs : MeasurableSet {p : (ℝ × ℝ × ℝ) × ℝ | p.2 ∈ Ioo a p.1.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst.fst)
    have hI : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
        if p.2 ∈ Ioo a p.1.1 then G p else 0) :=
      Measurable.ite hs hmG measurable_const
    exact hI.stronglyMeasurable.integral_prod_right'.measurable

/-- Joint endpoint measurability of the physical Dyson kernel on a
bounded-coefficient forward time slab. -/
theorem measurable_pointMassHeatSeries_joint {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {a B : ℝ} (hB : 0 ≤ B) (hAb : ∀ r > a, ∀ z, |A (r, z)| ≤ B) :
    Measurable (fun p : ℝ × ℝ × ℝ => pointMassHeatSeries A a p.2.2 p.1 p.2.1) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : ℝ × ℝ × ℝ) => ∑ k ∈ Finset.range n, pointMassHeatTerm A a p.2.2 k p.1 p.2.1)
    (fun n => Finset.measurable_sum _ fun k _ => measurable_pointMassHeatTerm_joint hA a k) ?_
  apply tendsto_pi_nhds.mpr
  intro p
  have hs : Summable (fun n => pointMassHeatTerm A a p.2.2 n p.1 p.2.1) := by
    by_cases hp : a < p.1
    · exact ((Real.summable_pow_div_factorial (B * (p.1 - a))).mul_right
        (heatKernel (p.1 - a) (p.2.1 - p.2.2))).of_norm_bounded fun n => by
        rw [Real.norm_eq_abs]
        exact abs_pointMassHeatTerm_le hA hB
          (fun r hr => hAb r hr.1) n ⟨hp, le_rfl⟩ p.2.1
    · apply summable_zero.congr
      intro n
      cases n with
      | zero => simp [pointMassHeatTerm, heatKernel, sub_pos, hp]
      | succ n => simp [pointMassHeatTerm, heatDuhamel, Ioo_eq_empty hp]
  exact hs.hasSum.tendsto_sum_nat

end SBM
