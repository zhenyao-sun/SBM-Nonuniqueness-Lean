import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SBM

theorem norm_sq_L2_eq_integral {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ z, g z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [RCLike.inner_apply, pow_two]

variable {A : Type*} [MeasurableSpace A] {μ ν : Measure A}

private theorem memLp_of_measure_le_real_smul {f : A → ℝ} {C : ℝ}
    (h : ν ≤ ENNReal.ofReal C • μ) (hf : MemLp f 2 μ) : MemLp f 2 ν :=
  (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure h

private noncomputable def L2DominationLinear {C : ℝ} (h : ν ≤ ENNReal.ofReal C • μ) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν where
  toFun g := (memLp_of_measure_le_real_smul h (Lp.memLp g)).toLp g
  map_add' f g := by
    have hAC : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul h
    apply Lp.ext
    filter_upwards [(memLp_of_measure_le_real_smul h (Lp.memLp (f + g))).coeFn_toLp,
      (memLp_of_measure_le_real_smul h (Lp.memLp f)).coeFn_toLp,
      (memLp_of_measure_le_real_smul h (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_measure_le_real_smul h (Lp.memLp f)).toLp f)
        ((memLp_of_measure_le_real_smul h (Lp.memLp g)).toLp g),
      (Lp.coeFn_add f g).filter_mono hAC.ae_le] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, h₅, Pi.add_apply, Pi.add_apply, h₂, h₃]
  map_smul' c f := by
    have hAC : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul h
    apply Lp.ext
    filter_upwards [(memLp_of_measure_le_real_smul h (Lp.memLp (c • f))).coeFn_toLp,
      (memLp_of_measure_le_real_smul h (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_measure_le_real_smul h (Lp.memLp f)).toLp f),
      (Lp.coeFn_smul c f).filter_mono hAC.ae_le] with z h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂]

/-- A measure bounded by a constant multiple of another measure
induces a bounded change-of-measure map on real L² classes. -/
noncomputable def L2DominationCLM {C : ℝ} (hC : 0 ≤ C) (h : ν ≤ ENNReal.ofReal C • μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  (L2DominationLinear h).mkContinuous (Real.sqrt C) fun g => by
    let u := L2DominationLinear h g
    have hEq : u =ᵐ[ν] (g : A → ℝ) := (memLp_of_measure_le_real_smul h (Lp.memLp g)).coeFn_toLp
    have hsq : ‖u‖ ^ 2 ≤ C * ‖g‖ ^ 2 := by
      rw [norm_sq_L2_eq_integral, norm_sq_L2_eq_integral,
        integral_congr_ae (hEq.mono fun _ hz => congrArg (· ^ 2) hz)]
      have hi := (Lp.memLp g).integrable_sq
      refine (integral_mono_measure h (ae_of_all _ fun z => sq_nonneg (g z))
        (hi.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]
    have hr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)] at hr

theorem L2DominationCLM_ae_eq {C : ℝ} (hC : 0 ≤ C) (h : ν ≤ ENNReal.ofReal C • μ)
    (g : Lp ℝ 2 μ) : (L2DominationCLM hC h g : A → ℝ) =ᵐ[ν] g :=
  (memLp_of_measure_le_real_smul h (Lp.memLp g)).coeFn_toLp

end SBM
