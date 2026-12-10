import SBM.OrnsteinUhlenbeckPrincipalEigenvalue
import Mathlib.Topology.Instances.RealVectorSpace

open Filter Set MeasureTheory
open scoped Topology NNReal InnerProductSpace

namespace SBM

private theorem real_mul_of_additive_nnreal (a : ℝ≥0 →+ ℝ) (ha : ContinuousAt a 0) (t : ℝ≥0) :
    a t = (t : ℝ) * a 1 := by
  let b : ℝ →+ ℝ :=
    { toFun := fun x => a (Real.toNNReal x) - a (Real.toNNReal (-x))
      map_zero' := by simp
      map_add' := by
        intro x y
        have hpart (z : ℝ) : (Real.toNNReal z : ℝ) - (Real.toNNReal (-z) : ℝ) = z := by
          rw [Real.coe_toNNReal', Real.coe_toNNReal']
          obtain hz | hz := le_or_gt 0 z
          · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
          · rw [max_eq_right hz.le, max_eq_left (neg_nonneg.mpr hz.le), zero_sub, neg_neg]
        have h : Real.toNNReal (x + y) + Real.toNNReal (-x) + Real.toNNReal (-y) =
            Real.toNNReal (-(x + y)) + Real.toNNReal x + Real.toNNReal y := by
          apply NNReal.eq
          simp only [NNReal.coe_add]
          linarith only [hpart x, hpart y, hpart (x + y)]
        have he := congrArg a h
        simp only [map_add] at he
        linarith only [he] }
  have hplus : ContinuousAt (fun x : ℝ => a (Real.toNNReal x)) 0 := by
    apply ContinuousAt.comp (g := a) (f := Real.toNNReal)
    · simpa using ha
    · fun_prop
  have hminus : ContinuousAt (fun x : ℝ => a (Real.toNNReal (-x))) 0 := by
    have hneg : ContinuousAt (fun x : ℝ => -x) 0 := by fun_prop
    have hplus' : ContinuousAt (fun x : ℝ => a (Real.toNNReal x)) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact hplus
    exact hplus'.comp hneg
  have hb : Continuous b := continuous_of_continuousAt_zero b (hplus.sub hminus)
  have hb_eq (s : ℝ≥0) : b (s : ℝ) = a s := by
    change a (Real.toNNReal (s : ℝ)) - a (Real.toNNReal (-(s : ℝ))) = _
    have hs : -(s : ℝ) ≤ 0 := neg_nonpos.mpr s.2
    rw [Real.toNNReal_of_nonpos hs, map_zero, sub_zero, Real.toNNReal_coe]
  have hs : b ((t : ℝ) • (1 : ℝ)) = (t : ℝ) • b 1 := map_real_smul b hb (t : ℝ) 1
  simpa [smul_eq_mul, hb_eq t, show b 1 = a 1 from hb_eq 1] using hs

/-- The principal eigenvalue of the stationary killed OU semigroup has
exponential time dependence. The exponent is fixed by the time-one norm. -/
theorem exists_ouKilledL2Semigroup_principalExponent {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ℓ = -Real.log ‖ouKilledL2Semigroup hF hFB 1‖ ∧
      ∃ f : GaussianL2, ‖f‖ = 1 ∧ (∀ᵐ x ∂pointSourceStandardGaussian, 0 < f x) ∧
        ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF hFB t‖ = Real.exp (-ℓ * (t : ℝ)) ∧
          ouKilledL2Semigroup hF hFB t f = Real.exp (-ℓ * (t : ℝ)) • f := by
  let T := ouKilledL2Semigroup hF hFB
  let α (t : ℝ≥0) := ‖T t‖
  obtain ⟨f, hf, hp, he⟩ := exists_ouKilledL2Semigroup_common_top_eigenvector hF hFB
  change ∀ t, T t f = α t • f at he
  have hn (t : ℝ≥0) : ‖T t f‖ = α t := by
    rw [he t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hf, mul_one]
  have h₀ : α 0 = 1 := by
    rw [← hn 0, show T 0 = ContinuousLinearMap.id ℝ GaussianL2 from ouKilledL2Semigroup_zero hF hFB]
    exact hf
  have hpos (t : ℝ≥0) : 0 < α t := by
    obtain h | ht := eq_or_lt_of_le t.2
    · have ht : t = 0 := Subtype.ext h.symm
      simp [ht, h₀]
    change 0 < ‖T t‖
    rw [show T t = ouKilledL2Operator hF hFB ht from ouKilledL2Semigroup_of_pos hF hFB ht]
    exact (exists_ouKilledL2Operator_top_eigenvector hF hFB ht).1
  have hmul (s t : ℝ≥0) : α (s + t) = α s * α t := by
    rw [← hn (s + t), show T (s + t) = (T s).comp (T t) from ouKilledL2Semigroup_add hF hFB s t,
      ContinuousLinearMap.comp_apply, he t, map_smul, norm_smul, hn s,
      Real.norm_eq_abs, abs_of_pos (hpos t), mul_comm]
  let a : ℝ≥0 →+ ℝ :=
    { toFun := fun t => Real.log (α t)
      map_zero' := by simp [h₀]
      map_add' := fun s t => by rw [hmul, Real.log_mul (hpos s).ne' (hpos t).ne'] }
  have htend : Tendsto α (𝓝 0) (𝓝 1) := by
    have h := (tendsto_ouKilledL2Semigroup_zero hF hFB f).norm
    change Tendsto (fun t => ‖T t f‖) (𝓝 0) (𝓝 ‖f‖) at h
    simpa only [hn, hf] using h
  have ha : ContinuousAt a 0 := by
    change Tendsto (fun t => Real.log (α t)) (𝓝 0) (𝓝 (Real.log (α 0)))
    rw [h₀]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp htend
  let ℓ := -Real.log (α 1)
  have hℓ : 0 ≤ ℓ := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (hpos 1).le
    rw [← hn 1, ← hf]
    exact norm_ouKilledL2Semigroup_apply_le hF hFB 1 f
  refine ⟨ℓ, hℓ, rfl, f, hf, hp, fun t => ?_⟩
  have hexp : α t = Real.exp (-ℓ * (t : ℝ)) := by
    have ht := real_mul_of_additive_nnreal a ha t
    change Real.log (α t) = (t : ℝ) * Real.log (α 1) at ht
    rw [← Real.exp_log (hpos t), ht, mul_comm]
    simp [ℓ]
  exact ⟨hexp, (he t).trans (congrArg (· • f) hexp)⟩

/-- A sign-changing eigenfunction has eigenvalue strictly below the principal
one. This applies to any nonzero odd eigenfunction once its eigenvalue is known. -/
theorem ouKilledL2Operator_eigenvalue_lt_top_of_changesSign {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t)
    {f : GaussianL2} {eigenvalue : ℝ} (he : ouKilledL2Operator hF hFB ht f = eigenvalue • f)
    (hpos : ¬ (∀ᵐ x ∂pointSourceStandardGaussian, f x ≤ 0))
    (hneg : ¬ (∀ᵐ x ∂pointSourceStandardGaussian, 0 ≤ f x)) :
    eigenvalue < ‖ouKilledL2Operator hF hFB ht‖ := by
  let T := ouKilledL2Operator hF hFB ht
  have hf : f ≠ 0 := by
    intro hz
    apply hneg
    rw [hz]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := pointSourceStandardGaussian)] with x hx
    exact hx.symm ▸ le_rfl
  change T f = eigenvalue • f at he
  change eigenvalue < ‖T‖
  have hn := T.le_opNorm f
  rw [he, norm_smul, Real.norm_eq_abs] at hn
  have hle : eigenvalue ≤ ‖T‖ :=
    (le_abs_self eigenvalue).trans (le_of_mul_le_mul_right hn (norm_pos_iff.mpr hf))
  refine lt_of_le_of_ne hle fun h => ?_
  rw [h] at he
  exact (ouKilledL2Operator_top_eigenvector_oneSign hF hFB ht he).elim hneg hpos

end SBM
