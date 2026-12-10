import SBM.PredictableDensity

open MeasureTheory Set Topology
open scoped InnerProductSpace

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The tested energy and all elementary cross pairings identify a
random variable with the Walsh integral of the specified integrand. -/
theorem WhiteNoise.eq_walshIntegral_of_elementary_pairings (W : WhiteNoise F)
    (g : PredictableL2 F) (X : Lp ℝ 2 P)
    (hEnergy : ‖X‖ ^ 2 = ‖g.squareIntegrable.toLp g.val‖ ^ 2)
    (hCross : ∀ (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A),
      let e := PredictableL2.elementary r A hA
      ⟪X, W.walshIntegral.integral e⟫_ℝ =
        ⟪g.squareIntegrable.toLp g.val, e.squareIntegrable.toLp e.val⟫_ℝ) :
    X = W.walshIntegral.integral g := by
  let Y := W.walshIntegral.integral g
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (X - Y)
  let D : Submodule ℝ (Lp ℝ 2 P) := LinearMap.ker L.toLinearMap
  have hD : IsClosed (D : Set (Lp ℝ 2 P)) := by
    change IsClosed {x | L x = 0}
    exact isClosed_eq L.continuous continuous_const
  have hElem (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A)
      (y : W.walshOperator.domain)
      (hy : y.val = (PredictableL2.elementary r A hA).squareIntegrable.toLp
        (PredictableL2.elementary r A hA).val) : W.walshOperator y ∈ D := by
    let e := PredictableL2.elementary r A hA
    have hy' : W.walshOperator y = W.walshIntegral.integral e :=
      W.eq_walshIntegral_of_graph_mem e _ (hy ▸ W.walshOperator.mem_graph y)
    change ⟪X - Y, W.walshOperator y⟫_ℝ = 0
    rw [hy', inner_sub_left, hCross r A hA, W.inner_walshIntegral]
    exact sub_self _
  obtain ⟨y, hy₁, hy₂⟩ := (LinearPMap.mem_graph_iff _).mp (W.walshIntegral_graph_mem g)
  have hyD := W.walshOperator_mem_closedSubmodule D hD hElem y
  have hInner : ⟪X - Y, Y⟫_ℝ = 0 := by
    change ⟪X - Y, W.walshOperator y⟫_ℝ = 0 at hyD
    have he : W.walshOperator y = Y := hy₂
    rw [he] at hyD
    exact hyD
  have hNorm : ‖X‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [W.walshIntegral.isometry]
    exact hEnergy
  have h₁ : ⟪X, Y⟫_ℝ = ‖Y‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hInner
    exact sub_eq_zero.mp hInner
  have h₂ : ‖X - Y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hNorm, h₁]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero h₂))

end SBM
