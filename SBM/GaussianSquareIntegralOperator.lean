import SBM.OrnsteinUhlenbeckPositivityImproving
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace SBM

/-- The real Hilbert space with the Gaussian reference measure of the OU kernel. -/
noncomputable abbrev GaussianL2 := Lp ℝ 2 pointSourceStandardGaussian

/-- Square-integrable families of rows in the Gaussian Hilbert space. -/
noncomputable abbrev GaussianRowL2 := Lp GaussianL2 2 pointSourceStandardGaussian

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private noncomputable def gaussianRowLinear (R : GaussianRowL2) : GaussianL2 →ₗ[ℝ] GaussianL2 where
  toFun f := (innerSL ℝ f).compLpL 2 pointSourceStandardGaussian R
  map_add' f g := by
    rw [map_add, ContinuousLinearMap.add_compLpL, ContinuousLinearMap.add_apply]
  map_smul' c f := by
    rw [map_smulₛₗ, ContinuousLinearMap.smul_compLpL, ContinuousLinearMap.smul_apply]
    rfl

private theorem gaussianRowLinear_norm_le (R : GaussianRowL2) (f : GaussianL2) :
    ‖gaussianRowLinear R f‖ ≤ ‖R‖ * ‖f‖ := by
  change ‖(innerSL ℝ f).compLpL 2 pointSourceStandardGaussian R‖ ≤ _
  calc
    _ ≤ ‖(innerSL ℝ f).compLpL 2 pointSourceStandardGaussian‖ * ‖R‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖innerSL ℝ f‖ * ‖R‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)
    _ = _ := by rw [innerSL_apply_norm, mul_comm]

private noncomputable def gaussianRowBounded (R : GaussianRowL2) : GaussianL2 →L[ℝ] GaussianL2 :=
  (gaussianRowLinear R).mkContinuous ‖R‖ (gaussianRowLinear_norm_le R)

/-- A square-integrable family of rows defines an integral operator. The
construction is linear and continuous in the family of rows. -/
noncomputable def gaussianRowOperator : GaussianRowL2 →L[ℝ] (GaussianL2 →L[ℝ] GaussianL2) := by
  let L : GaussianRowL2 →ₗ[ℝ] (GaussianL2 →L[ℝ] GaussianL2) :=
    { toFun := gaussianRowBounded
      map_add' := fun R S => by
        ext1 f
        change (innerSL ℝ f).compLpL 2 pointSourceStandardGaussian (R + S) =
          (innerSL ℝ f).compLpL 2 pointSourceStandardGaussian R +
          (innerSL ℝ f).compLpL 2 pointSourceStandardGaussian S
        exact map_add _ _ _
      map_smul' := fun c R => by
        ext1 f
        change (innerSL ℝ f).compLpL 2 pointSourceStandardGaussian (c • R) =
          c • (innerSL ℝ f).compLpL 2 pointSourceStandardGaussian R
        exact map_smul _ _ _ }
  exact L.mkContinuous 1 (fun R => by
    rw [one_mul]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg R) (gaussianRowLinear_norm_le R))

theorem gaussianRowOperator_apply_ae (R : GaussianRowL2) (f : GaussianL2) :
    ⇑(gaussianRowOperator R f) =ᵐ[pointSourceStandardGaussian] fun x => ⟪f, R x⟫_ℝ :=
  (innerSL ℝ f).coeFn_compLpL R

private theorem gaussianRowOperator_indicator (c : GaussianL2) {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : pointSourceStandardGaussian s ≠ ⊤) (f : GaussianL2) :
    gaussianRowOperator (indicatorConstLp 2 hs hμs c) f =
      ⟪f, c⟫_ℝ • (indicatorConstLp 2 hs hμs (1 : ℝ) : GaussianL2) := by
  apply Lp.ext
  filter_upwards [gaussianRowOperator_apply_ae (indicatorConstLp 2 hs hμs c) f,
    indicatorConstLp_coeFn (E := GaussianL2) (p := 2) (c := c) (hs := hs) (hμs := hμs),
    indicatorConstLp_coeFn (E := ℝ) (p := 2) (c := 1) (hs := hs) (hμs := hμs),
    Lp.coeFn_smul ⟪f, c⟫_ℝ (indicatorConstLp 2 hs hμs (1 : ℝ))] with x hx h₁ h₂ h₃
  rw [hx, h₃, Pi.smul_apply, h₁, h₂]
  by_cases hm : x ∈ s <;> simp [hm]

/-- Every square-integrable Gaussian family of rows gives a compact
operator. Indicator rows give rank-one operators, and the result extends
to all rows by the closedness of compact operators and simple-function density. -/
theorem isCompactOperator_gaussianRowOperator (R : GaussianRowL2) :
    IsCompactOperator (gaussianRowOperator R) := by
  refine Lp.induction (by simp : (2 : ENNReal) ≠ ⊤)
    (fun R : GaussianRowL2 => IsCompactOperator (gaussianRowOperator R)) ?_ ?_ ?_ R
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    let u : GaussianL2 := indicatorConstLp 2 hs hμs.ne (1 : ℝ)
    refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ zero_lt_one,
      (fun r : ℝ => r • u) '' Icc (-‖c‖) ‖c‖,
      isCompact_Icc.image (continuous_id.smul continuous_const), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf₀ : ‖f‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hf)
    have hi : |⟪f, c⟫_ℝ| ≤ ‖c‖ :=
      (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) f c :
        |⟪f, c⟫_ℝ| ≤ ‖f‖ * ‖c‖).trans
        (mul_le_of_le_one_left (norm_nonneg _) hf₀)
    exact ⟨⟪f, c⟫_ℝ, abs_le.mp hi, (gaussianRowOperator_indicator c hs hμs.ne f).symm⟩
  · intro f g hf hg hfg h₁ h₂
    rw [map_add]
    exact h₁.add h₂
  · exact isClosed_setOf_isCompactOperator.preimage gaussianRowOperator.continuous

theorem gaussianL2_norm_sq (f : GaussianL2) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂pointSourceStandardGaussian := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [RCLike.inner_apply, pow_two]

end SBM
