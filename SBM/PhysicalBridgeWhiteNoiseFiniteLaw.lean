import SBM.WhiteNoiseCoordinate
import SBM.FiniteGaussianNoise
import SBM.PhysicalBridgeDrivingLaw

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SBM

private theorem volume_bridgeSpatialInterval : volume (Ioc (0 : ℝ) 1) = 1 := by
  norm_num [Real.volume_Ioc]

private theorem volume_bridgeSpatialInterval_lt_top : volume (Ioc (0 : ℝ) 1) < ∞ := by
  rw [volume_bridgeSpatialInterval]
  exact ENNReal.one_lt_top

private def bridgeSpatialRectangle (t : ℝ≥0) : Rectangle where
  start := 0
  stop := t
  nonneg_start := le_rfl
  start_le_stop := t.property
  spatial := Ioc 0 1
  measurable_spatial := measurableSet_Ioc
  finite_spatial := volume_bridgeSpatialInterval_lt_top

private theorem rectangleCovariance_bridgeSpatialRectangle (s t : ℝ≥0) :
    rectangleCovariance (bridgeSpatialRectangle s) (bridgeSpatialRectangle t) =
      min (s : ℝ) t := by
  rw [rectangleCovariance_eq]
  simp [bridgeSpatialRectangle]

/-- The raw time coordinate of white noise over the unit-length interval
`(0, 1]`. Its indicator is a unit spatial L² weight. -/
abbrev WhiteNoise.bridgeUnitCoordinate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : StochasticBasis Ω P} (W : WhiteNoise F) : ℝ≥0 → Ω → ℝ :=
  W.coordinate (Ioc 0 1) measurableSet_Ioc volume_bridgeSpatialInterval_lt_top

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} (W : WhiteNoise F)

omit [IsProbabilityMeasure P] in
private theorem WhiteNoise.map_bridgeUnitCoordinate_sum {ι : Type*} [Fintype ι]
    (t : ι → ℝ≥0) (a : ι → ℝ) :
    P.map (fun ω => ∑ i, a i * W.bridgeUnitCoordinate (t i) ω) =
      gaussianReal 0 (∑ i, ∑ j, a i * a j * min (t i : ℝ) (t j : ℝ)).toNNReal := by
  let e := (Fintype.equivFin ι).symm
  have h := W.gaussian (Fintype.card ι) (bridgeSpatialRectangle ∘ t ∘ e) (a ∘ e)
  simp only [Function.comp_apply, rectangleCovariance_bridgeSpatialRectangle] at h
  have hval (ω : Ω) (i : ι) :
      W.value (bridgeSpatialRectangle (t i)) ω = W.bridgeUnitCoordinate (t i) ω := rfl
  simp_rw [hval] at h
  have hsum (ω : Ω) : (∑ i : Fin (Fintype.card ι), a (e i) * W.bridgeUnitCoordinate (t (e i)) ω) =
      ∑ i : ι, a i * W.bridgeUnitCoordinate (t i) ω :=
    e.sum_comp (fun i => a i * W.bridgeUnitCoordinate (t i) ω)
  have hinner (i : ι) : (∑ j : Fin (Fintype.card ι), a i * a (e j) * min (t i : ℝ) (t (e j) : ℝ)) =
      ∑ j : ι, a i * a j * min (t i : ℝ) (t j : ℝ) :=
    e.sum_comp (fun j => a i * a j * min (t i : ℝ) (t j : ℝ))
  simp_rw [hsum, hinner] at h
  exact h.trans (congrArg (fun v : ℝ => gaussianReal 0 v.toNNReal)
    (e.sum_comp fun i => ∑ j, a i * a j * min (t i : ℝ) (t j : ℝ)))

private def innovationTime {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (i : Fin n) (b : Bool) : ℝ≥0 :=
  if b then t i.succ else t i.castSucc

private noncomputable def innovationCoefficient {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (i : Fin n) (b : Bool) : ℝ :=
  if b then -((t i.castSucc : ℝ) / (t i.succ : ℝ)) else 1

private noncomputable def innovationCovariance {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (i j : Fin n) : ℝ :=
  ∑ b : Bool, ∑ c : Bool, innovationCoefficient t i b * innovationCoefficient t j c *
    min (innovationTime t i b : ℝ) (innovationTime t j c : ℝ)

private theorem innovationCovariance_comm {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (i j : Fin n) :
    innovationCovariance t i j = innovationCovariance t j i := by
  unfold innovationCovariance
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm (innovationCoefficient t i c), min_comm]

private theorem innovationCovariance_of_lt {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) {i j : Fin n} (hij : i < j) (hi : 0 < t i.succ) :
    innovationCovariance t i j = 0 := by
  have hp (b c : Bool) : innovationTime t i b ≤ innovationTime t j c := by
    have h := ht (Fin.succ_le_castSucc_iff.mpr hij)
    cases b <;> cases c <;> simp only [innovationTime, Bool.false_eq_true, if_false, if_true]
    · exact (ht (Fin.castSucc_le_succ i)).trans h
    · exact ((ht (Fin.castSucc_le_succ i)).trans h).trans (ht (Fin.castSucc_le_succ j))
    · exact h
    · exact h.trans (ht (Fin.castSucc_le_succ j))
  unfold innovationCovariance
  have hp' (b c : Bool) : (innovationTime t i b : ℝ) ≤ (innovationTime t j c : ℝ) := hp b c
  simp_rw [min_eq_left (hp' _ _)]
  simp only [Fintype.sum_bool, innovationTime, innovationCoefficient, Bool.false_eq_true,
    if_false, if_true, one_mul, mul_one]
  have hi' : (t i.succ : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  field_simp [hi']
  ring

private theorem innovationCovariance_diag {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) (i : Fin n) (hi : 0 < t i.succ) :
    innovationCovariance t i i =
      (t i.castSucc : ℝ) * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) / (t i.succ : ℝ) := by
  have h : (t i.castSucc : ℝ) ≤ (t i.succ : ℝ) := ht (Fin.castSucc_le_succ i)
  simp only [innovationCovariance, Fintype.sum_bool, innovationTime, innovationCoefficient,
    Bool.false_eq_true, if_false, if_true, min_self, min_eq_left h, min_eq_right h,
    one_mul, mul_one]
  have hi' : (t i.succ : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  field_simp [hi']
  ring

private theorem innovationCovariance_eq {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) (ht₀ : ∀ i : Fin n, 0 < t i.succ) (i j : Fin n) :
    innovationCovariance t i j = if i = j then
      (t i.castSucc : ℝ) * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) / (t i.succ : ℝ) else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, innovationCovariance_of_lt ht h (ht₀ i)]
  · simpa using innovationCovariance_diag ht i (ht₀ i)
  · rw [if_neg h.ne', innovationCovariance_comm, innovationCovariance_of_lt ht h (ht₀ j)]

private theorem gaussianProduct_map_sum {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (a : ι → ℝ) :
    (Measure.pi fun i => gaussianReal 0 (v i)).map (fun z => ∑ i, a i * z i) =
      gaussianReal 0 (∑ i, (a i ^ 2).toNNReal * v i) := by
  classical
  let μ := Measure.pi fun i => gaussianReal 0 (v i)
  let X (i : ι) (z : ι → ℝ) := a i * z i
  have hXm (i : ι) : Measurable (X i) := measurable_const.mul (measurable_pi_apply i)
  have hI : iIndepFun X μ :=
    (iIndepFun_pi (fun _ => aemeasurable_id)).comp (fun i x => a i * x)
      (fun _ => measurable_const.mul measurable_id)
  have hl (i : ι) : μ.map (X i) = gaussianReal 0 ((a i ^ 2).toNNReal * v i) := by
    have h := (measurePreserving_eval (fun j => gaussianReal 0 (v j)) i).map_eq
    change μ.map ((fun x => a i * x) ∘ Function.eval i) = _
    have hm : Measurable (fun x : ℝ => a i * x) := measurable_const.mul measurable_id
    rw [← Measure.map_map hm (measurable_pi_apply i)]
    change (μ.map (Function.eval i)).map (fun x : ℝ => a i * x) = _
    rw [show μ.map (Function.eval i) = _ from h, gaussianReal_map_const_mul, mul_zero]
    congr 2
    exact NNReal.eq (by simp [sq_nonneg])
  have hs (s : Finset ι) : μ.map (fun z => ∑ i ∈ s, X i z) =
      gaussianReal 0 (∑ i ∈ s, (a i ^ 2).toNNReal * v i) := by
    induction s using Finset.induction_on with
    | empty => simp [gaussianReal_zero_var, Measure.map_const]
    | insert i s hi ih =>
      have ih' : μ.map (∑ j ∈ s, X j) =
          gaussianReal 0 (∑ j ∈ s, (a j ^ 2).toNNReal * v j) := by
        simpa only [← Finset.sum_apply] using ih
      have h := gaussianReal_add_gaussianReal_of_indepFun
        (hI.indepFun_finset_sum_of_notMem hXm hi).symm (hl i) ih'
      change μ.map (fun z => X i z + (∑ j ∈ s, X j) z) = _ at h
      simpa only [Finset.sum_insert hi, Finset.sum_apply, zero_add] using h
  exact hs Finset.univ

/-- The finite backward innovations of the normalized white-noise
coordinate are mutually independent, with the exact bridge variances. -/
theorem WhiteNoise.map_bridgeUnitCoordinate_innovations {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) (ht₀ : ∀ i : Fin n, 0 < t i.succ) :
    P.map (fun ω i => W.bridgeUnitCoordinate (t i.castSucc) ω -
      ((t i.castSucc : ℝ) / (t i.succ : ℝ)) * W.bridgeUnitCoordinate (t i.succ) ω) =
        physicalBridgeInnovationProduct (fun i => t i) := by
  let Y (ω : Ω) (i : Fin n) := W.bridgeUnitCoordinate (t i.castSucc) ω -
    ((t i.castSucc : ℝ) / (t i.succ : ℝ)) * W.bridgeUnitCoordinate (t i.succ) ω
  have hcoord (s : ℝ≥0) : Measurable (W.bridgeUnitCoordinate s) :=
    W.measurable_value (bridgeSpatialRectangle s)
  have hY : Measurable Y :=
    measurable_pi_lambda _ (fun i => (hcoord _).sub ((hcoord _).const_mul _))
  change P.map Y = _
  letI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  apply finite_real_law_ext
  intro a
  rw [Measure.map_map (Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul (measurable_pi_apply i))) hY]
  let T (i : Fin n × Bool) := innovationTime t i.1 i.2
  let A (i : Fin n × Bool) := a i.1 * innovationCoefficient t i.1 i.2
  have hy : (fun z : Fin n → ℝ => ∑ i, a i * z i) ∘ Y =
      fun ω => ∑ i, A i * W.bridgeUnitCoordinate (T i) ω := by
    funext ω
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [A, T, Y, innovationTime, innovationCoefficient]
    ring
  rw [hy, W.map_bridgeUnitCoordinate_sum T A, physicalBridgeInnovationProduct,
    gaussianProduct_map_sum]
  let v (i : Fin n) := (t i.castSucc : ℝ) * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) / (t i.succ : ℝ)
  have hv (i : Fin n) : 0 ≤ v i :=
    div_nonneg (mul_nonneg (t i.castSucc).property (sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))))
      (t i.succ).property
  have hvar : (∑ i, ∑ j, A i * A j * min (T i : ℝ) (T j : ℝ)) =
      ∑ i : Fin n, ∑ j : Fin n, a i * a j * innovationCovariance t i j := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [innovationCovariance, A, T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hvar]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, a i * a j * innovationCovariance t i j) =
      ∑ i, a i ^ 2 * v i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [innovationCovariance_diag ht i (ht₀ i), pow_two]
    · intro j _ h
      rw [innovationCovariance_eq ht ht₀ i j, if_neg h.symm, mul_zero]
    · simp
  rw [hdiag]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hv i)),
    NNReal.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (hv i)])

end SBM
