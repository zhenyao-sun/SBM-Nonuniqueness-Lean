import SBM.WalshConstruction
import Mathlib.Topology.Algebra.Module.LinearPMap

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private theorem pastIndicator_memLp (r : Rectangle) (A : Set Ω)
    (hA : MeasurableSet[F.filtration r.start] A) :
    MemLp (A.indicator (fun _ => (1 : ℝ))) 2 P :=
  memLp_indicator_const 2 (F.filtration.le _ _ hA) 1 (Or.inr (measure_lt_top P A).ne)

omit [IsProbabilityMeasure P] in
private theorem pastRectangle_measurable (r : Rectangle) (A : Set Ω)
    (hA : MeasurableSet[F.filtration r.start] A) :
    MeasurableSet (A ×ˢ r.region) :=
  (F.filtration.le _ _ hA).prod r.measurableSet_region

private theorem pastRectangle_finite (r : Rectangle) (A : Set Ω) :
    noiseProductMeasure P (A ×ˢ r.region) ≠ ∞ := by
  rw [noiseProductMeasure, Measure.prod_prod]
  exact (ENNReal.mul_lt_top (measure_lt_top P A) r.intensity_region_lt_top).ne

private noncomputable def WhiteNoise.elementaryPair (W : WhiteNoise F)
    (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A) :
    Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P :=
  ⟨indicatorConstLp 2 (pastRectangle_measurable r A hA) (pastRectangle_finite r A) 1,
    (W.memLp_mul_value_of_past r (measurable_const.indicator hA)
      (pastIndicator_memLp r A hA)).toLp (fun ω => A.indicator (fun _ => 1) ω * W.value r ω)⟩

private theorem WhiteNoise.elementaryPair_inner (W : WhiteNoise F)
    (r q : Rectangle) (A B : Set Ω) (hA : MeasurableSet[F.filtration r.start] A)
    (hB : MeasurableSet[F.filtration q.start] B) :
    ⟪(W.elementaryPair r A hA).1, (W.elementaryPair q B hB).1⟫_ℝ =
      ⟪(W.elementaryPair r A hA).2, (W.elementaryPair q B hB).2⟫_ℝ := by
  let X : Ω → ℝ := A.indicator (fun _ => 1)
  let Y : Ω → ℝ := B.indicator (fun _ => 1)
  have hXA : Measurable[F.filtration r.start] X := measurable_const.indicator hA
  have hYB : Measurable[F.filtration q.start] Y := measurable_const.indicator hB
  have hX := pastIndicator_memLp r A hA
  have hY := pastIndicator_memLp q B hB
  unfold WhiteNoise.elementaryPair
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (pastRectangle_measurable r A hA) (pastRectangle_measurable q B hB)
    (pastRectangle_finite r A) (pastRectangle_finite q B), L2.inner_def]
  have hωprod :
      (fun ω => X ω * Y ω) = (A ∩ B).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [Set.indicator, X, Y, ha, hb]
  calc
    _ = (∫ ω, X ω * Y ω ∂P) * rectangleCovariance r q := by
      rw [prod_inter_prod, noiseProductMeasure, measureReal_prod_prod, hωprod,
        integral_indicator_const (1 : ℝ) ((F.filtration.le _ _ hA).inter (F.filtration.le _ _ hB))]
      simp [rectangleCovariance, measureReal_def, smul_eq_mul]
    _ = ∫ ω, (X ω * W.value r ω) * (Y ω * W.value q ω) ∂P :=
      (W.integral_mul_predictable_rectangles r q hXA hYB hX hY).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(W.memLp_mul_value_of_past r hXA hX).coeFn_toLp,
        (W.memLp_mul_value_of_past q hYB hY).coeFn_toLp] with ω hr hq
      rw [hr, hq]
      simpa [RCLike.inner_apply] using mul_comm (X ω * W.value r ω) (Y ω * W.value q ω)

private def WhiteNoise.elementaryPairs (W : WhiteNoise F) :
    Set (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P) :=
  {p | ∃ (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A),
    p = W.elementaryPair r A hA}

private noncomputable def WhiteNoise.elementaryGraph (W : WhiteNoise F) :
    Submodule ℝ (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P) :=
  Submodule.span ℝ W.elementaryPairs

private theorem WhiteNoise.elementaryGraph_inner_eq (W : WhiteNoise F)
    {p q : Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P}
    (hp : p ∈ W.elementaryGraph) (hq : q ∈ W.elementaryGraph) :
    ⟪p.1, q.1⟫_ℝ = ⟪p.2, q.2⟫_ℝ := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => ⟪x.1, y.1⟫_ℝ = ⟪x.2, y.2⟫_ℝ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq
  · rintro _ _ ⟨r, A, hA, rfl⟩ ⟨s, B, hB, rfl⟩
    exact W.elementaryPair_inner r s A B hA hB
  · intro _ _
    simp
  · intro _ _
    simp
  · intro _ _ _ _ _ _ h₁ h₂
    simp [inner_add_left, h₁, h₂]
  · intro _ _ _ _ _ _ h₁ h₂
    simp [inner_add_right, h₁, h₂]
  · intro _ _ _ _ _ h
    simp [real_inner_smul_left, h]
  · intro _ _ _ _ _ h
    simp [real_inner_smul_right, h]

/-- The closed graph is an isometric relation. This extends the elementary
construction to the closure of its domain. -/
private theorem WhiteNoise.elementaryGraphClosure_norm_eq (W : WhiteNoise F)
    (p : Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P)
    (hp : p ∈ W.elementaryGraph.topologicalClosure) :
    ‖p.1‖ = ‖p.2‖ := by
  have hclosed : IsClosed {p : Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P |
      ‖p.1‖ = ‖p.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  have hsub : (W.elementaryGraph : Set (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P)) ⊆
      {q : Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P | ‖q.1‖ = ‖q.2‖} := by
    intro q hq
    have h := W.elementaryGraph_inner_eq hq hq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    change ‖q.1‖ = ‖q.2‖
    nlinarith [norm_nonneg q.1, norm_nonneg q.2]
  exact closure_minimal hsub hclosed hp

/-- The closed Walsh operator on the closure of the elementary integrands.
Identifying its domain with all predictable (L^2) is a density problem. -/
noncomputable def WhiteNoise.walshOperator (W : WhiteNoise F) :
    LinearPMap ℝ (Lp ℝ 2 (noiseProductMeasure P)) (Lp ℝ 2 P) :=
  W.elementaryGraph.topologicalClosure.toLinearPMap

private theorem WhiteNoise.elementaryGraphClosure_vertical_zero (W : WhiteNoise F)
    (p : Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P)
    (hp : p ∈ W.elementaryGraph.topologicalClosure) (hzero : p.1 = 0) : p.2 = 0 := by
  have h := W.elementaryGraphClosure_norm_eq p hp
  rw [hzero, norm_zero, eq_comm, norm_eq_zero] at h
  exact h

theorem WhiteNoise.norm_walshOperator (W : WhiteNoise F) (x : W.walshOperator.domain) :
    ‖W.walshOperator x‖ = ‖x.val‖ := by
  have hgraph := W.elementaryGraph.topologicalClosure.mem_graph_toLinearPMap
    W.elementaryGraphClosure_vertical_zero x
  exact (W.elementaryGraphClosure_norm_eq _ hgraph).symm

/-- The domain of the closed Walsh operator is a closed subspace of ambient (L^2). -/
theorem WhiteNoise.isClosed_walshOperator_domain (W : WhiteNoise F) :
    IsClosed (W.walshOperator.domain : Set (Lp ℝ 2 (noiseProductMeasure P))) := by
  let C := W.elementaryGraph.topologicalClosure
  let proj : C → Lp ℝ 2 (noiseProductMeasure P) := fun p => p.val.1
  have hproj : Isometry proj := by
    apply Isometry.of_dist_eq
    intro p q
    change dist p.val.1 q.val.1 = dist p.val q.val
    rw [Prod.dist_eq]
    have h := W.elementaryGraphClosure_norm_eq (p.val - q.val) (C.sub_mem p.property q.property)
    change ‖p.val.1 - q.val.1‖ = ‖p.val.2 - q.val.2‖ at h
    simp only [dist_eq_norm, ← h, max_self]
  letI : CompleteSpace C := isClosed_closure.completeSpace_coe
  have hclosed := hproj.isClosedEmbedding.isClosed_range
  have hdom : range proj = (W.walshOperator.domain : Set (Lp ℝ 2 (noiseProductMeasure P))) := by
    ext x
    change x ∈ range proj ↔ x ∈ C.map (LinearMap.fst ℝ _ _)
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.val, p.property, hp⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨⟨p, hp⟩, hx⟩
  rwa [hdom] at hclosed

/-- The closed Walsh operator acts on each elementary rectangle by its
past-event indicator times the associated white-noise increment. -/
theorem WhiteNoise.walshOperator_elementary (W : WhiteNoise F)
    (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A) :
    ∃ x : W.walshOperator.domain,
      x.val = (PredictableL2.elementary r A hA).squareIntegrable.toLp
        (PredictableL2.elementary r A hA).val ∧
      (W.walshOperator x : Ω → ℝ) =ᵐ[P] A.indicator (W.value r) := by
  have hmem : W.elementaryPair r A hA ∈ W.elementaryGraph.topologicalClosure :=
    W.elementaryGraph.le_topologicalClosure (Submodule.subset_span ⟨r, A, hA, rfl⟩)
  have hgraph : W.walshOperator.graph = W.elementaryGraph.topologicalClosure :=
    Submodule.toLinearPMap_graph_eq _ W.elementaryGraphClosure_vertical_zero
  rw [← hgraph, LinearPMap.mem_graph_iff] at hmem
  obtain ⟨x, hx₁, hx₂⟩ := hmem
  refine ⟨x, hx₁, ?_⟩
  rw [hx₂]
  refine (W.memLp_mul_value_of_past r (measurable_const.indicator hA)
    (pastIndicator_memLp r A hA)).coeFn_toLp.trans ?_
  exact ae_of_all _ fun ω => by
    by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]

/-- A continuous linear map between two measure-dependent product
spaces sends the closed Walsh graph into the second graph whenever
it sends every elementary rectangle pair there. -/
theorem WhiteNoise.walsh_graph_mem_of_elementary_into
    {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {G : StochasticBasis Ξ Q}
    (W : WhiteNoise F) (W' : WhiteNoise G)
    (L : (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P) →L[ℝ]
      (Lp ℝ 2 (noiseProductMeasure Q) × Lp ℝ 2 Q))
    (helem : ∀ (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A)
      (x : W.walshOperator.domain),
      x.val = (PredictableL2.elementary r A hA).squareIntegrable.toLp
        (PredictableL2.elementary r A hA).val →
        L (x.val, W.walshOperator x) ∈ W'.walshOperator.graph)
    (x : W.walshOperator.domain) : L (x.val, W.walshOperator x) ∈ W'.walshOperator.graph := by
  have hsource : W.walshOperator.graph = W.elementaryGraph.topologicalClosure :=
    Submodule.toLinearPMap_graph_eq _ W.elementaryGraphClosure_vertical_zero
  have htarget : W'.walshOperator.graph = W'.elementaryGraph.topologicalClosure :=
    Submodule.toLinearPMap_graph_eq _ W'.elementaryGraphClosure_vertical_zero
  let D := W'.walshOperator.graph.comap L.toLinearMap
  have hD : IsClosed (D : Set (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P)) := by
    change IsClosed (L ⁻¹' (W'.walshOperator.graph : Set _))
    rw [htarget]
    exact W'.elementaryGraph.isClosed_topologicalClosure.preimage L.continuous
  have hSpan : W.elementaryGraph ≤ D := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, A, hA, rfl⟩
    have hmem : W.elementaryPair r A hA ∈ W.walshOperator.graph := by
      rw [hsource]
      exact W.elementaryGraph.le_topologicalClosure (Submodule.subset_span ⟨r, A, hA, rfl⟩)
    obtain ⟨y, hy₁, hy₂⟩ := (LinearPMap.mem_graph_iff _).mp hmem
    have hy : (y.val, W.walshOperator y) = W.elementaryPair r A hA := Prod.ext hy₁ hy₂
    have h := helem r A hA y hy₁
    rwa [hy] at h
  have hx := W.walshOperator.mem_graph x
  rw [hsource] at hx
  exact closure_minimal hSpan hD hx

/-- To show that a pair of continuous linear maps preserves the closed Walsh
graph, it suffices to check each elementary rectangle. -/
theorem WhiteNoise.walsh_graph_mem_of_elementary
    (W : WhiteNoise F)
    (L : (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P) →L[ℝ]
      (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P))
    (helem : ∀ (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A)
      (x : W.walshOperator.domain),
      x.val = (PredictableL2.elementary r A hA).squareIntegrable.toLp
        (PredictableL2.elementary r A hA).val →
        L (x.val, W.walshOperator x) ∈ W.walshOperator.graph)
    (x : W.walshOperator.domain) :
    L (x.val, W.walshOperator x) ∈ W.walshOperator.graph :=
  W.walsh_graph_mem_of_elementary_into W L helem x

/-- Every value of the closed Walsh operator lies in any closed linear
subspace containing its elementary values. -/
theorem WhiteNoise.walshOperator_mem_closedSubmodule (W : WhiteNoise F)
    (D : Submodule ℝ (Lp ℝ 2 P)) (hD : IsClosed (D : Set (Lp ℝ 2 P)))
    (helem : ∀ (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A)
      (x : W.walshOperator.domain),
      x.val = (PredictableL2.elementary r A hA).squareIntegrable.toLp
        (PredictableL2.elementary r A hA).val → W.walshOperator x ∈ D)
    (x : W.walshOperator.domain) : W.walshOperator x ∈ D := by
  have hg : W.walshOperator.graph = W.elementaryGraph.topologicalClosure :=
    Submodule.toLinearPMap_graph_eq _ W.elementaryGraphClosure_vertical_zero
  let E := D.comap (LinearMap.snd ℝ (Lp ℝ 2 (noiseProductMeasure P)) (Lp ℝ 2 P))
  have hE : IsClosed (E : Set (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P)) := by
    change IsClosed (Prod.snd ⁻¹' (D : Set (Lp ℝ 2 P)))
    exact hD.preimage continuous_snd
  have hSpan : W.elementaryGraph ≤ E := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, A, hA, rfl⟩
    have hmem : W.elementaryPair r A hA ∈ W.walshOperator.graph := by
      rw [hg]
      exact W.elementaryGraph.le_topologicalClosure (Submodule.subset_span ⟨r, A, hA, rfl⟩)
    obtain ⟨y, hy₁, hy₂⟩ := (LinearPMap.mem_graph_iff _).mp hmem
    change (W.elementaryPair r A hA).2 ∈ D
    rw [← hy₂]
    exact helem r A hA y hy₁
  have hx := W.walshOperator.mem_graph x
  rw [hg] at hx
  exact closure_minimal hSpan hE hx

end SBM
