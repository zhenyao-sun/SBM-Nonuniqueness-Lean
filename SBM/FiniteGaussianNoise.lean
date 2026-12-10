import SBM.WhiteNoise

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace SBM

private theorem map_finset_sum_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P) (v : ι → ℝ≥0)
    (hLaw : ∀ i, P.map (X i) = gaussianReal 0 (v i)) (s : Finset ι) :
    P.map (fun ω => ∑ i ∈ s, X i ω) = gaussianReal 0 (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussianReal_zero_var, Measure.map_const]
  | insert i s hi ih =>
    have ih' : P.map (∑ j ∈ s, X j) = gaussianReal 0 (∑ j ∈ s, v j) := by
      simpa only [← Finset.sum_apply] using ih
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (hIndep.indepFun_finset_sum_of_notMem hX hi).symm (hLaw i) ih'
    change P.map (fun ω => X i ω + (∑ j ∈ s, X j) ω) = _ at h
    simpa only [Finset.sum_insert hi, Finset.sum_apply, zero_add] using h

section Atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite rectangle family's membership pattern determines disjoint
measurable atoms of space-time. -/
def rectangleAtom (R : ι → Rectangle) (S : Finset ι) : Set SpaceTime :=
  {p | ∀ i, p ∈ (R i).region ↔ i ∈ S}

theorem measurableSet_rectangleAtom (R : ι → Rectangle) (S : Finset ι) :
    MeasurableSet (rectangleAtom R S) := by
  classical
  have heq : rectangleAtom R S = ⋂ i, if i ∈ S then (R i).region else (R i).regionᶜ := by
    ext p
    simp only [rectangleAtom, mem_setOf_eq, mem_iInter]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [heq]
  exact MeasurableSet.iInter fun i => by
    split
    · exact (R i).measurableSet_region
    · exact (R i).measurableSet_region.compl

omit [Fintype ι] [DecidableEq ι] in
private theorem rectangleAtom_intensity_lt_top (R : ι → Rectangle) {S : Finset ι}
    (hS : S.Nonempty) : intensity (rectangleAtom R S) < ∞ := by
  obtain ⟨i, hi⟩ := hS
  exact (measure_mono (show rectangleAtom R S ⊆ (R i).region from fun _ hp => (hp i).mpr hi)).trans_lt
    (R i).intensity_region_lt_top

/-- The finite Gaussian law is built from one independent scalar normal
per membership atom, with variance given by the atom intensity. -/
noncomputable def rectangleGaussianLaw (R : ι → Rectangle) : Measure (ι → ℝ) :=
  (Measure.pi (fun S : Finset ι => gaussianReal 0 (intensity (rectangleAtom R S)).toNNReal)).map
    (fun ω i => ∑ S : Finset ι, (if i ∈ S then 1 else 0) * ω S)

private theorem measurable_rectangleGaussianLaw_map :
    Measurable (fun (ω : Finset ι → ℝ) (i : ι) =>
      ∑ S : Finset ι, (if i ∈ S then 1 else 0) * ω S) := by
  apply measurable_pi_lambda
  intro i
  exact Finset.measurable_sum _ (fun S _ => measurable_const.mul (measurable_pi_apply S))

instance (R : ι → Rectangle) : IsProbabilityMeasure (rectangleGaussianLaw R) :=
  Measure.isProbabilityMeasure_map (measurable_rectangleGaussianLaw_map (ι := ι)).aemeasurable

private theorem sum_rectangleAtom_energy (R : ι → Rectangle) (a : ι → ℝ) :
    (∑ S : Finset ι, (∑ i ∈ S, a i) ^ 2 * (intensity (rectangleAtom R S)).toReal) =
      ∫ p, (∑ i : ι, (R i).region.indicator (fun _ => a i) p) ^ 2 ∂intensity := by
  classical
  have hi (S : Finset ι) :
      Integrable ((rectangleAtom R S).indicator (fun _ => (∑ i ∈ S, a i) ^ 2)) intensity := by
    by_cases hS : S.Nonempty
    · rw [integrable_indicator_iff (measurableSet_rectangleAtom R S)]
      letI : IsFiniteMeasure (intensity.restrict (rectangleAtom R S)) :=
        ⟨by simpa using rectangleAtom_intensity_lt_top R hS⟩
      exact integrable_const _
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  calc
    _ = ∑ S : Finset ι, ∫ p, (rectangleAtom R S).indicator
        (fun _ => (∑ i ∈ S, a i) ^ 2) p ∂intensity := by
      apply Finset.sum_congr rfl
      intro S _
      rw [integral_indicator (measurableSet_rectangleAtom R S), integral_const, smul_eq_mul,
        measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]
    _ = ∫ p, ∑ S : Finset ι, (rectangleAtom R S).indicator
        (fun _ => (∑ i ∈ S, a i) ^ 2) p ∂intensity :=
      (integral_finset_sum _ (fun S _ => hi S)).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        let S₀ := Finset.univ.filter (fun i => p ∈ (R i).region)
        have hmem (i : ι) : i ∈ S₀ ↔ p ∈ (R i).region := by simp [S₀]
        have hAtom : p ∈ rectangleAtom R S₀ := fun i => (hmem i).symm
        have hsum : (∑ i : ι, (R i).region.indicator (fun _ => a i) p) = ∑ i ∈ S₀, a i := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          simp [Set.indicator]
        change (∑ S, (rectangleAtom R S).indicator (fun _ => (∑ i ∈ S, a i) ^ 2) p) = _
        dsimp only
        rw [hsum, Finset.sum_eq_single S₀]
        · simp [indicator_of_mem hAtom]
        · intro S _ hS
          rw [indicator_of_notMem]
          intro hp
          apply hS
          ext i
          exact (hp i).symm.trans (hmem i).symm
        · simp

/-- A linear combination of the finite Gaussian family is centered
normal with variance equal to the squared intensity norm of the
corresponding rectangle step function. -/
theorem map_rectangleGaussianLaw_sum (R : ι → Rectangle) (a : ι → ℝ) :
    (rectangleGaussianLaw R).map (fun z => ∑ i, a i * z i) =
      gaussianReal 0 (Real.toNNReal
        (∫ p, (∑ i : ι, (R i).region.indicator (fun _ => a i) p) ^ 2 ∂intensity)) := by
  classical
  let v (S : Finset ι) : ℝ≥0 := (intensity (rectangleAtom R S)).toNNReal
  let Q := Measure.pi (fun S : Finset ι => gaussianReal 0 (v S))
  let c (S : Finset ι) : ℝ := ∑ i ∈ S, a i
  let X (S : Finset ι) (ω : Finset ι → ℝ) := c S * ω S
  have hXm (S : Finset ι) : Measurable (X S) :=
    measurable_const.mul (measurable_pi_apply S)
  have hPi : iIndepFun (fun (S : Finset ι) (ω : Finset ι → ℝ) => ω S) Q :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hXi : iIndepFun X Q := hPi.comp (fun S r => c S * r) (fun _ => measurable_const.mul measurable_id)
  have hXlaw (S : Finset ι) : Q.map (X S) = gaussianReal 0 ((c S ^ 2).toNNReal * v S) := by
    have hE := (measurePreserving_eval (fun S : Finset ι => gaussianReal 0 (v S)) S).map_eq
    change Q.map ((fun r => c S * r) ∘ (fun ω : Finset ι → ℝ => ω S)) = _
    have hmul : Measurable (fun r : ℝ => c S * r) := measurable_const.mul measurable_id
    rw [← Measure.map_map hmul (measurable_pi_apply S)]
    change (Q.map (Function.eval S)).map (fun r : ℝ => c S * r) = _
    rw [show Q.map (Function.eval S) = _ from hE, gaussianReal_map_const_mul, mul_zero]
    congr 1
    congr 1
    exact NNReal.eq (by simp [sq_nonneg])
  have hsum := map_finset_sum_gaussian hXm hXi (fun S => (c S ^ 2).toNNReal * v S)
    hXlaw Finset.univ
  have heq : (fun (ω : Finset ι → ℝ) =>
      ∑ i : ι, a i * (∑ S : Finset ι, (if i ∈ S then 1 else 0) * ω S)) =
        fun ω => ∑ S, X S ω := by
    funext ω
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [show X S ω = ∑ i ∈ S, a i * ω S by
      simp only [X, c, Finset.sum_mul]]
    calc
      _ = ∑ i : ι, if i ∈ S then a i * ω S else 0 := by
        apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ S <;> simp [hi]
      _ = _ := by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp]
  rw [rectangleGaussianLaw, Measure.map_map
    (Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i)))
    (measurable_rectangleGaussianLaw_map (ι := ι)), Function.comp_def, heq, hsum]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sum, Real.coe_toNNReal _ (integral_nonneg (fun _ => sq_nonneg _)),
    ← sum_rectangleAtom_energy]
  apply Finset.sum_congr rfl
  intro S _
  simp [c, v, ENNReal.coe_toNNReal_eq_toReal, sq_nonneg]

end Atoms

theorem finite_real_law_ext {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : ι → ℝ, μ.map (fun z => ∑ i, a i * z i) = ν.map (fun z => ∑ i, a i * z i)) :
    μ = ν := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  have hL : (L : (ι → ℝ) → ℝ) = fun z => ∑ i, L (Pi.single i 1) * z i := by
    funext z
    calc
      L z = L (∑ i, z i • Pi.single (M := fun _ : ι => ℝ) i (1 : ℝ)) := congrArg L (pi_eq_sum_univ' z)
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hL, h]

/-- Restriction and repeated coordinates preserve the finite Gaussian
rectangle laws. -/
theorem map_rectangleGaussianLaw_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (R : ι → Rectangle) (f : κ → ι) :
    (rectangleGaussianLaw R).map (fun (z : ι → ℝ) (j : κ) => z (f j)) =
      rectangleGaussianLaw (R ∘ f) := by
  classical
  have hm : Measurable (fun (z : ι → ℝ) (j : κ) => z (f j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (f j))
  letI : IsProbabilityMeasure ((rectangleGaussianLaw R).map (fun (z : ι → ℝ) (j : κ) => z (f j))) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply finite_real_law_ext
  intro a
  let b (i : ι) := ∑ j : κ, if f j = i then a j else 0
  have hsum (p : ι → ℝ) : (∑ j : κ, a j * p (f j)) = ∑ i : ι, b i * p i := by
    simp_rw [b, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have hfun : ((fun (w : κ → ℝ) => ∑ j, a j * w j) ∘
      (fun (z : ι → ℝ) (j : κ) => z (f j))) = fun z => ∑ i, b i * z i :=
    funext hsum
  rw [Measure.map_map (Finset.measurable_sum _ (fun j _ =>
    measurable_const.mul (measurable_pi_apply j))) hm, hfun,
    map_rectangleGaussianLaw_sum, map_rectangleGaussianLaw_sum]
  have heq (p : SpaceTime) :
      (∑ i : ι, (R i).region.indicator (fun _ => b i) p) =
        ∑ j : κ, ((R ∘ f) j).region.indicator (fun _ => a j) p := by
    calc
      _ = ∑ i : ι, b i * (R i).region.indicator (fun _ => (1 : ℝ)) p := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : p ∈ (R i).region <;> simp [Set.indicator, hi]
      _ = ∑ j : κ, a j * (R (f j)).region.indicator (fun _ => (1 : ℝ)) p :=
        (hsum (fun i => (R i).region.indicator (fun _ => (1 : ℝ)) p)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : p ∈ (R (f j)).region <;> simp [Set.indicator, hj]
  simp_rw [heq]

end SBM
