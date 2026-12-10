import SBM.L2MeasureDomination
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter
open scoped ENNReal

namespace SBM

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} [SFinite P] {μ : Measure E} [SFinite μ]

private noncomputable def rowPairing (μ : Measure E) (k g : Ω × E → ℝ) : Ω → ℝ :=
  fun ω => ∫ y, k (ω, y) * g (ω, y) ∂μ

omit [SFinite P] in
private theorem rowPairing_congr {k g h : Ω × E → ℝ} (he : g =ᵐ[P.prod μ] h) :
    rowPairing μ k g =ᵐ[P] rowPairing μ k h := by
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hω
  exact integral_congr_ae (hω.mono fun _ hz => congrArg (_ * ·) hz)

private theorem rowPairing_memLp_and_sq_bound {k g : Ω × E → ℝ}
    (hk : MemLp k 2 (P.prod μ)) (hg : MemLp g 2 (P.prod μ))
    {C : ℝ} (hC : 0 ≤ C)
    (hrows : ∀ᵐ ω ∂P, (∫ y, k (ω, y) ^ 2 ∂μ) ≤ C ^ 2) :
    MemLp (rowPairing μ k g) 2 P ∧
      (∫ ω, rowPairing μ k g ω ^ 2 ∂P) ≤ C ^ 2 * ∫ z, g z ^ 2 ∂P.prod μ := by
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hpair := (hk.integrable_mul hg).integral_prod_left
  have hg2 := hg.integrable_sq.integral_prod_left
  have hab : ∀ᵐ ω ∂P, |rowPairing μ k g ω| ≤ C * Real.sqrt (∫ y, g (ω, y) ^ 2 ∂μ) := by
    filter_upwards [hk.integrable_sq.prod_right_ae, hg.integrable_sq.prod_right_ae, hrows,
      Measure.ae_ae_of_ae_prod hk.aestronglyMeasurable.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hg.aestronglyMeasurable.ae_eq_mk] with ω hkω hgω hω hkm₀ hgm₀
    have hkm' : (fun y => k (ω, y)) =ᵐ[μ] fun y => hk.aestronglyMeasurable.mk k (ω, y) := hkm₀
    have hgm' : (fun y => g (ω, y)) =ᵐ[μ] fun y => hg.aestronglyMeasurable.mk g (ω, y) := hgm₀
    have hkm : AEStronglyMeasurable (fun y => k (ω, y)) μ :=
      (hk.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr hkm'.symm
    have hgm : AEStronglyMeasurable (fun y => g (ω, y)) μ :=
      (hg.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr hgm'.symm
    have hkL := (memLp_two_iff_integrable_sq hkm).2 hkω
    have hgL := (memLp_two_iff_integrable_sq hgm).2 hgω
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp (μ := μ)
      (f := fun y => |k (ω, y)|) (g := fun y => |g (ω, y)|)
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
      (by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hkL.norm)
      (by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hgL.norm)
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] at h
    calc
      _ ≤ ∫ y, |k (ω, y)| * |g (ω, y)| ∂μ := by
        simpa only [rowPairing, Real.norm_eq_abs, abs_mul] using
          (norm_integral_le_integral_norm (fun y => k (ω, y) * g (ω, y)) (μ := μ))
      _ ≤ Real.sqrt (∫ y, k (ω, y) ^ 2 ∂μ) * Real.sqrt (∫ y, g (ω, y) ^ 2 ∂μ) := h
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.sqrt_sq hC] using Real.sqrt_le_sqrt hω) (Real.sqrt_nonneg _)
  have hsq : ∀ᵐ ω ∂P, rowPairing μ k g ω ^ 2 ≤
      C ^ 2 * (∫ y, g (ω, y) ^ 2 ∂μ) := by
    filter_upwards [hab] with ω hω
    have hh := pow_le_pow_left₀ (abs_nonneg _) hω 2
    simpa only [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using hh
  have hi : Integrable (fun ω => rowPairing μ k g ω ^ 2) P := by
    apply (hg2.const_mul (C ^ 2)).mono' (hpair.aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable
    exact hsq.mono fun ω hω => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hω
  refine ⟨(memLp_two_iff_integrable_sq hpair.aestronglyMeasurable).2 hi, ?_⟩
  refine (integral_mono_ae hi (hg2.const_mul (C ^ 2)) hsq).trans_eq ?_
  rw [integral_const_mul, integral_prod _ hg.integrable_sq]

private theorem rowPairing_add {k g h : Ω × E → ℝ} (hk : MemLp k 2 (P.prod μ))
    (hg : MemLp g 2 (P.prod μ)) (hh : MemLp h 2 (P.prod μ)) :
    rowPairing μ k (g + h) =ᵐ[P] rowPairing μ k g + rowPairing μ k h := by
  filter_upwards [(hk.integrable_mul hg).prod_right_ae, (hk.integrable_mul hh).prod_right_ae] with ω h₁ h₂
  change (∫ y, k (ω, y) * (g (ω, y) + h (ω, y)) ∂μ) = _
  simp only [mul_add, rowPairing, Pi.add_apply]
  exact integral_add h₁ h₂

omit [MeasurableSpace Ω] [SFinite μ] in
private theorem rowPairing_smul (k g : Ω × E → ℝ) (r : ℝ) :
    rowPairing μ k (r • g) = r • rowPairing μ k g := by
  funext ω
  change (∫ y, k (ω, y) * (r * g (ω, y)) ∂μ) = r * ∫ y, k (ω, y) * g (ω, y) ∂μ
  simp_rw [mul_left_comm (k _), integral_const_mul]

private noncomputable def L2BoundedRowLinear (k : Ω × E → ℝ) (hk : MemLp k 2 (P.prod μ))
    {C : ℝ} (hC : 0 ≤ C)
    (hrows : ∀ᵐ ω ∂P, (∫ y, k (ω, y) ^ 2 ∂μ) ≤ C ^ 2) :
    Lp ℝ 2 (P.prod μ) →ₗ[ℝ] Lp ℝ 2 P where
  toFun g := (rowPairing_memLp_and_sq_bound hk (Lp.memLp g) hC hrows).1.toLp (rowPairing μ k g)
  map_add' g h := by
    have hsum := rowPairing_congr (k := k) (Lp.coeFn_add g h)
    have he := hsum.trans (rowPairing_add hk (Lp.memLp g) (Lp.memLp h))
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ he
  map_smul' r g := by
    simp only [RingHom.id_apply]
    have he := (rowPairing_congr (k := k) (Lp.coeFn_smul r g)).trans
      (EventuallyEq.of_eq (rowPairing_smul k g r))
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ he

/-- Pairing with uniformly square-integrable rows extends to a
bounded linear map from product L² to the base L² space. -/
noncomputable def L2BoundedRowCLM (k : Ω × E → ℝ) (hk : MemLp k 2 (P.prod μ))
    {C : ℝ} (hC : 0 ≤ C) (hrows : ∀ᵐ ω ∂P, (∫ y, k (ω, y) ^ 2 ∂μ) ≤ C ^ 2) :
    Lp ℝ 2 (P.prod μ) →L[ℝ] Lp ℝ 2 P :=
  (L2BoundedRowLinear k hk hC hrows).mkContinuous C fun g => by
    let z := L2BoundedRowLinear k hk hC hrows g
    have hpair := rowPairing_memLp_and_sq_bound hk (Lp.memLp g) hC hrows
    have hZ : (z : Ω → ℝ) =ᵐ[P] rowPairing μ k g := hpair.1.coeFn_toLp
    have hsq : ‖z‖ ^ 2 ≤ C ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_sq_L2_eq_integral, norm_sq_L2_eq_integral,
        integral_congr_ae (hZ.mono fun _ h => congrArg (· ^ 2) h)]
      exact hpair.2
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC, Real.sqrt_sq (norm_nonneg _)] at h

theorem L2BoundedRowCLM_ae_eq (k : Ω × E → ℝ) (hk : MemLp k 2 (P.prod μ))
    {C : ℝ} (hC : 0 ≤ C) (hrows : ∀ᵐ ω ∂P, (∫ y, k (ω, y) ^ 2 ∂μ) ≤ C ^ 2)
    (g : Lp ℝ 2 (P.prod μ)) :
    (L2BoundedRowCLM k hk hC hrows g : Ω → ℝ) =ᵐ[P] fun ω => ∫ y, k (ω, y) * g (ω, y) ∂μ :=
  (rowPairing_memLp_and_sq_bound hk (Lp.memLp g) hC hrows).1.coeFn_toLp

end SBM
