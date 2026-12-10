import SBM.UnitRectangleMomentChaining
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SBM

/-- The two-parameter dyadic moment estimate gives a continuous
modification on the unit rectangle. Every fixed-site input is
preserved almost surely, without presupposing sample continuity. -/
theorem exists_continuousModification_unitRectangle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : (ℝ × ℝ) → Ω → ℝ)
    (hX : ∀ z ∈ unitTimeSpaceRectangle, Measurable (X z))
    {p q γ K : ℝ} (hp : 0 < p) (hγ : 0 < γ) (hq : 2 < q - γ * p) (hK : 0 ≤ K)
    (hMom : ∀ z ∈ unitTimeSpaceRectangle, ∀ w ∈ unitTimeSpaceRectangle,
      ∫⁻ ω, ENNReal.ofReal (|X z ω - X w ω| ^ p) ∂P ≤ ENNReal.ofReal (K * dist z w ^ q)) :
    ∃ Y : (ℝ × ℝ) → Ω → ℝ,
      (∀ z ∈ unitTimeSpaceRectangle, Measurable (Y z)) ∧
      (∀ ω, ContinuousOn (fun z => Y z ω) unitTimeSpaceRectangle) ∧
      ∀ z ∈ unitTimeSpaceRectangle, Y z =ᵐ[P] X z := by
  classical
  obtain ⟨D, _, hD⟩ := measure_rectangleGoodEdges_compl_le hp hγ hq
  let A (n : ℕ) : ℝ := n + 1
  have hA (n : ℕ) : 0 < A n := by unfold A; positivity
  let Good := ⋃ n : ℕ, rectangleGoodEdges X γ (A n)
  have hGoodM : MeasurableSet Good := by
    apply MeasurableSet.iUnion
    intro n
    change MeasurableSet {ω | ∀ k (e : RectangleEdge k),
      |X (rectangleEdgeFinish k e) ω - X (rectangleEdgeStart k e) ω| ≤ A n * rectangleMesh k ^ γ}
    simp_rw [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun e => measurableSet_le
      (continuous_abs.measurable.comp ((hX _ (rectangleEdgeFinish_mem k e)).sub
        (hX _ (rectangleEdgeStart_mem k e)))) measurable_const
  have hGood : ∀ᵐ ω ∂P, ω ∈ Good := by
    apply ae_iff.mpr
    apply le_antisymm _ bot_le
    have ha : Tendsto A atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n => ENNReal.ofReal (D * K / A n ^ p)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp ha))
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    intro n
    exact (measure_mono (compl_subset_compl.mpr (subset_iUnion (fun j : ℕ => rectangleGoodEdges X γ (A j)) n))).trans
      (hD P X hX K hK hMom (A n) (hA n))
  let values (z : ℝ × ℝ) (n : ℕ) := X (rectangleApproximation n z)
  let Y (z : ℝ × ℝ) (ω : Ω) := if ω ∈ Good then liminf (fun n => values z n ω) atTop else 0
  have hLim (ω : Ω) (hω : ω ∈ Good) (z : ℝ × ℝ) (hz : z ∈ unitTimeSpaceRectangle) :
      Tendsto (fun n => values z n ω) atTop (𝓝 (Y z ω)) := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hω
    simp only [Y, if_pos hω, values]
    exact tendsto_rectangleDyadicValues (f := fun y => X y ω) hγ (hA n).le hn hz
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro z hz
    exact Measurable.ite hGoodM (Measurable.liminf fun n => hX _ (rectangleApproximation_mem n hz)) measurable_const
  · intro ω
    by_cases hω : ω ∈ Good
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hω
      have hHolder (z w : ℝ × ℝ) (hz : z ∈ unitTimeSpaceRectangle) (hw : w ∈ unitTimeSpaceRectangle) :=
        abs_sub_le_rectangleChaining_of_tendsto (f := fun y => X y ω) (g := fun y => Y y ω)
          (hLim ω hω) hγ (hA n).le hn hz hw
      intro z hz
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hc : Continuous (fun w : ℝ × ℝ => rectangleChainingConstant γ * A n * dist w z ^ γ) :=
        continuous_const.mul ((Real.continuous_rpow_const hγ.le).comp (continuous_id.dist continuous_const))
      have ht : Tendsto (fun w : ℝ × ℝ => rectangleChainingConstant γ * A n * dist w z ^ γ)
          (𝓝[unitTimeSpaceRectangle] z) (𝓝 0) := by
        have hh : ContinuousWithinAt (fun w : ℝ × ℝ => rectangleChainingConstant γ * A n * dist w z ^ γ)
            unitTimeSpaceRectangle z := hc.continuousWithinAt
        simpa only [dist_self, Real.zero_rpow hγ.ne', mul_zero] using hh.tendsto
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
      filter_upwards [self_mem_nhdsWithin] with w hw
      simpa only [Real.dist_eq] using hHolder w z hw hz
    · simpa only [Y, if_neg hω] using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) unitTimeSpaceRectangle)
  · intro z hz
    have hValues (n : ℕ) : Measurable (values z n) := hX _ (rectangleApproximation_mem n hz)
    have hToY : TendstoInMeasure P (values z) atTop (Y z) :=
      tendstoInMeasure_of_tendsto_ae (fun n => (hValues n).aestronglyMeasurable)
        (hGood.mono fun ω hω => hLim ω hω z hz)
    have hToX : TendstoInMeasure P (values z) atTop (X z) := by
      apply tendstoInMeasure_iff_dist.mpr
      intro ε hε
      have hq₀ : 0 < q := by nlinarith
      have hDist : Tendsto (fun n => dist (rectangleApproximation n z) z) atTop (𝓝 0) :=
        squeeze_zero (fun _ => dist_nonneg) (fun n => dist_rectangleApproximation n hz)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have hBound : Tendsto (fun n => ENNReal.ofReal
          (K * dist (rectangleApproximation n z) z ^ q / (ε / 2) ^ p)) atTop (𝓝 0) := by
        have hPow := ((Real.continuous_rpow_const hq₀.le).tendsto 0).comp hDist
        simp only [Real.zero_rpow hq₀.ne'] at hPow
        simpa only [ENNReal.ofReal_zero, mul_zero, zero_div] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((hPow.const_mul K).div_const ((ε / 2) ^ p))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound (fun _ => bot_le) (fun n => ?_)
      refine (measure_mono (show {ω | ε ≤ dist (values z n ω) (X z ω)} ⊆
        {ω | ε / 2 < |values z n ω - X z ω|} from fun ω hω => ?_)).trans ?_
      · change ε ≤ dist (values z n ω) (X z ω) at hω
        rw [Real.dist_eq] at hω
        exact (show ε / 2 < ε by linarith).trans_le hω
      · exact measure_abs_gt_le_of_rpow_moment P ((hValues n).sub (hX z hz)) hp (by positivity)
          (hMom _ (rectangleApproximation_mem n hz) _ hz)
    exact tendstoInMeasure_ae_unique hToY hToX

end SBM
