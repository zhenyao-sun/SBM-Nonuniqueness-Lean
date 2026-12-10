import SBM.GaussianNoiseLaw

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace SBM

private theorem linearForm_finset_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → ℝ)) (z : ι → ℝ) :
    L z = ∑ i, L (Pi.single i 1) * z i := by
  calc
    _ = L (∑ i, z i • Pi.single (M := fun _ : ι => ℝ) i 1) := congrArg L (pi_eq_sum_univ' z)
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem map_gaussianRectangleNoiseLaw_finite_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Rectangle) (a : ι → ℝ) :
    gaussianRectangleNoiseLaw.map (fun ω => ∑ i, a i * ω (R i)) =
      gaussianReal 0 (Real.toNNReal
        (∫ p, (∑ i : ι, (R i).region.indicator (fun _ => a i) p) ^ 2 ∂intensity)) := by
  have htuple : Measurable (fun (ω : Rectangle → ℝ) (i : ι) => ω (R i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (R i))
  have hsum : Measurable (fun z : ι → ℝ => ∑ i, a i * z i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  change gaussianRectangleNoiseLaw.map
    ((fun z : ι → ℝ => ∑ i, a i * z i) ∘ (fun ω i => ω (R i))) = _
  rw [← Measure.map_map hsum htuple, map_gaussianRectangleNoiseLaw_tuple,
    map_rectangleGaussianLaw_sum]

private theorem integrable_sq_rectangle_sum {ι : Type*} [Fintype ι] (R : ι → Rectangle)
    (a : ι → ℝ) :
    Integrable (fun p => (∑ i : ι, (R i).region.indicator (fun _ => a i) p) ^ 2) intensity := by
  apply MemLp.integrable_sq
  exact memLp_finset_sum _ fun i _ => memLp_indicator_const 2
    (R i).measurableSet_region _ (Or.inr (R i).intensity_region_lt_top.ne)

private theorem split_rectangle_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ι → Rectangle) (S : κ → Rectangle)
    (hRS : ∀ i j, Disjoint (R i).region (S j).region) (a : ι → ℝ) (b : κ → ℝ) :
    (∫ p, (∑ i : ι ⊕ κ, ((Sum.elim R S) i).region.indicator
        (fun _ => (Sum.elim a b) i) p) ^ 2 ∂intensity) =
      (∫ p, (∑ i : ι, (R i).region.indicator (fun _ => a i) p) ^ 2 ∂intensity) +
        ∫ p, (∑ j : κ, (S j).region.indicator (fun _ => b j) p) ^ 2 ∂intensity := by
  have hpoint (p : SpaceTime) :
      (∑ i : ι, (R i).region.indicator (fun _ => a i) p) *
        (∑ j : κ, (S j).region.indicator (fun _ => b j) p) = 0 := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hp : p ∈ (R i).region
    · have hs : p ∉ (S j).region := fun hs => (Set.disjoint_left.mp (hRS i j)) hp hs
      simp [indicator_of_notMem hs]
    · simp [indicator_of_notMem hp]
  calc
    _ = ∫ p, ((∑ i : ι, (R i).region.indicator (fun _ => a i) p) ^ 2 +
          (∑ j : κ, (S j).region.indicator (fun _ => b j) p) ^ 2) ∂intensity := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      dsimp only
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [add_sq, mul_assoc, hpoint p, mul_zero, add_zero]
    _ = _ := integral_add (integrable_sq_rectangle_sum R a) (integrable_sq_rectangle_sum S b)

/-- The finite tuples of rectangle coordinates for disjoint families of
space-time sets are independent under the canonical Gaussian law. -/
theorem indepFun_gaussianRectangleNoiseLaw_disjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ι → Rectangle) (S : κ → Rectangle)
    (hRS : ∀ i j, Disjoint (R i).region (S j).region) :
    IndepFun (fun (ω : Rectangle → ℝ) i => ω (R i)) (fun ω j => ω (S j))
      gaussianRectangleNoiseLaw := by
  classical
  let U := fun (ω : Rectangle → ℝ) (i : ι) => ω (R i)
  let V := fun (ω : Rectangle → ℝ) (j : κ) => ω (S j)
  have hU : Measurable U := measurable_pi_lambda _ (fun i => measurable_pi_apply (R i))
  have hV : Measurable V := measurable_pi_lambda _ (fun j => measurable_pi_apply (S j))
  have hUV : Measurable (fun ω => (U ω, V ω)) := hU.prodMk hV
  let P := gaussianRectangleNoiseLaw
  letI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  letI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  letI : IsProbabilityMeasure (P.map fun ω => (U ω, V ω)) :=
    Measure.isProbabilityMeasure_map hUV.aemeasurable
  apply (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mpr
  apply charFunDual_eq_prod_iff.mp
  intro L
  let L₁ := L.comp (ContinuousLinearMap.inl ℝ (ι → ℝ) (κ → ℝ))
  let L₂ := L.comp (ContinuousLinearMap.inr ℝ (ι → ℝ) (κ → ℝ))
  let a (i : ι) := L₁ (Pi.single i 1)
  let b (j : κ) := L₂ (Pi.single j 1)
  have hL₁ : (L₁ : (ι → ℝ) → ℝ) ∘ U = fun ω => ∑ i, a i * ω (R i) :=
    funext fun ω => linearForm_finset_sum L₁ (U ω)
  have hL₂ : (L₂ : (κ → ℝ) → ℝ) ∘ V = fun ω => ∑ j, b j * ω (S j) :=
    funext fun ω => linearForm_finset_sum L₂ (V ω)
  have hL : (L : ((ι → ℝ) × (κ → ℝ)) → ℝ) ∘ (fun ω => (U ω, V ω)) =
      fun ω => ∑ i : ι ⊕ κ, (Sum.elim a b) i * ω ((Sum.elim R S) i) := by
    funext ω
    rw [Fintype.sum_sum_type]
    change L (U ω, V ω) = _
    rw [← L.comp_inl_add_comp_inr]
    change L₁ (U ω) + L₂ (V ω) = _
    rw [linearForm_finset_sum L₁, linearForm_finset_sum L₂]
    rfl
  change charFunDual (P.map fun ω => (U ω, V ω)) L =
    charFunDual (P.map U) L₁ * charFunDual (P.map V) L₂
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    charFunDual_eq_charFun_map_one, Measure.map_map L.continuous.measurable hUV,
    Measure.map_map L₁.continuous.measurable hU, Measure.map_map L₂.continuous.measurable hV,
    hL, hL₁, hL₂]
  unfold P
  simp only [map_gaussianRectangleNoiseLaw_finite_sum, split_rectangle_energy R S hRS,
    charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Real.toNNReal_add (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _)), NNReal.coe_add, Complex.ofReal_add]
  rw [← Complex.exp_add]
  congr 1
  ring

end SBM
