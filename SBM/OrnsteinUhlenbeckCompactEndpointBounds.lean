import SBM.InfinitePointSourcePrincipalEndpoints
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory Set Filter
open scoped InnerProductSpace NNReal

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem killedKernel_nonneg {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 ≤ ouKilledReferenceKernel F B t x y :=
  (mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos ht x y).le).trans
    (ouKilledReferenceKernel_bounds hF hFB ht x y).1

private theorem inner_gaussianL2_eq_integral (f g : GaussianL2) :
    ⟪f, g⟫_ℝ = ∫ z, f z * g z ∂pointSourceStandardGaussian := by
  simp [L2.inner_def, RCLike.inner_apply, mul_comm]

/-- Split a positive-time killed relative kernel at both endpoints.
The remaining time acts between two Gaussian Hilbert-space rows. -/
theorem ouKilledReferenceKernel_eq_inner_split {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {a u b : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hb : 0 < b) (x y : ℝ) :
    ouKilledReferenceKernel F B (a + (u + b)) x y =
      ⟪ouKilledL2Operator hF hFB hu (ouGaussianRow hF hFB hb y),
        ouGaussianRow hF hFB ha x⟫_ℝ := by
  let T := ouKilledL2Operator hF hFB hu
  let k := ouKilledReferenceKernel F B
  let X := ouGaussianRow hF hFB ha x
  let Y := ouGaussianRow hF hFB hb y
  have hY : ∀ᵐ z ∂pointSourceStandardGaussian, T Y z = k (u + b) z y := by
    filter_upwards [ouKilledL2Operator_apply_ae hF hFB hu Y] with z hz
    change T Y z = ∫ w, k u z w * Y w ∂pointSourceStandardGaussian at hz
    rw [hz]
    change (∫ w, k u z w * Y w ∂pointSourceStandardGaussian) =
      ouKilledReferenceKernel F B (u + b) z y
    rw [← integral_ouKilledReferenceKernel_mul hF hFB hu hb z y]
    apply integral_congr_ae
    filter_upwards [ouGaussianRow_coe_ae hF hFB hb y] with w hw
    rw [show Y w = k b y w from hw, show k b y w = k b w y from ouKilledReferenceKernel_symm hF hFB hb y w]
  rw [inner_gaussianL2_eq_integral, ← integral_ouKilledReferenceKernel_mul hF hFB ha (add_pos hu hb) x y]
  apply integral_congr_ae
  filter_upwards [hY, ouGaussianRow_coe_ae hF hFB ha x] with z hz hx
  change k a x z * k (u + b) z y = T Y z * X z
  rw [hz, show X z = k a x z from hx, mul_comm]

private theorem norm_ouGaussianRow_le_compact {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {a : ℝ} (ha : 0 < a)
    {R x : ℝ} (hx : |x| ≤ R) :
    ‖ouGaussianRow hF hFB ha x‖ ≤ heatKernel (ouVariance a) 0 / heatKernel 1 R := by
  let M := heatKernel (ouVariance a) 0 / heatKernel 1 R
  have hM : 0 ≤ M := div_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
  have hb : ∀ᵐ y ∂pointSourceStandardGaussian, |ouGaussianRow hF hFB ha x y| ≤ M :=
    (ouGaussianRow_coe_ae hF hFB ha x).mono fun y hy => by
      change ouGaussianRow hF hFB ha x y = ouKilledReferenceKernel F B a x y at hy
      rw [hy, abs_of_nonneg (killedKernel_nonneg hF hFB ha x y)]
      exact (ouKilledReferenceKernel_bounds hF hFB ha x y).2.trans
        (freeOUReferenceKernel_le_compact_start ha hx y)
  have hs : ‖ouGaussianRow hF hFB ha x‖ ^ 2 ≤ M ^ 2 := by
    rw [gaussianL2_norm_sq, ← show (∫ _y : ℝ, M ^ 2 ∂pointSourceStandardGaussian) = M ^ 2 by simp]
    exact integral_mono_ae (Lp.memLp _).integrable_sq (integrable_const _)
      (hb.mono fun y hy => by
        change (ouGaussianRow hF hFB ha x y) ^ 2 ≤ M ^ 2
        rw [← sq_abs (ouGaussianRow hF hFB ha x y)]
        exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hM hs

private theorem killedOperator_inner_mono_nonneg {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {u : ℝ} (hu : 0 < u)
    {f g f' g' : GaussianL2}
    (hf : ∀ᵐ x ∂pointSourceStandardGaussian, 0 ≤ f x)
    (hg : ∀ᵐ x ∂pointSourceStandardGaussian, 0 ≤ g x)
    (hf' : ∀ᵐ x ∂pointSourceStandardGaussian, f x ≤ f' x)
    (hg' : ∀ᵐ x ∂pointSourceStandardGaussian, g x ≤ g' x) :
    ⟪ouKilledL2Operator hF hFB hu f, g⟫_ℝ ≤
      ⟪ouKilledL2Operator hF hFB hu f', g'⟫_ℝ := by
  let T := ouKilledL2Operator hF hFB hu
  let k := ouKilledReferenceKernel F B u
  have hpos (x : ℝ) : 0 ≤ ∫ y, k x y * f y ∂pointSourceStandardGaussian :=
    integral_nonneg_of_ae (hf.mono fun y hy => mul_nonneg (killedKernel_nonneg hF hFB hu x y) hy)
  have hmono (x : ℝ) :
      (∫ y, k x y * f y ∂pointSourceStandardGaussian) ≤
        ∫ y, k x y * f' y ∂pointSourceStandardGaussian :=
    integral_mono_ae
      ((ouKilledReferenceKernel_row_memLp_two hF hFB hu x).integrable_mul (Lp.memLp f))
      ((ouKilledReferenceKernel_row_memLp_two hF hFB hu x).integrable_mul (Lp.memLp f'))
      (hf'.mono fun y hy => mul_le_mul_of_nonneg_left hy (killedKernel_nonneg hF hFB hu x y))
  rw [inner_gaussianL2_eq_integral, inner_gaussianL2_eq_integral]
  refine integral_mono_ae ((Lp.memLp (T f)).integrable_mul (Lp.memLp g))
    ((Lp.memLp (T f')).integrable_mul (Lp.memLp g')) ?_
  filter_upwards [ouKilledL2Operator_apply_ae hF hFB hu f, ouKilledL2Operator_apply_ae hF hFB hu f',
    hg, hg'] with x hx hx' hg₀ hgg
  rw [hx, hx']
  exact mul_le_mul (hmono x) hgg hg₀ ((hpos x).trans (hmono x))

private theorem indicator_Icc_inner_pos {φ : GaussianL2}
    (hφ : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < φ x) :
    let I := Icc (-1 : ℝ) 1
    let e : GaussianL2 := indicatorConstLp 2 (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
      (measure_ne_top pointSourceStandardGaussian I) 1
    0 < ⟪e, φ⟫_ℝ := by
  let I := Icc (-1 : ℝ) 1
  let e : GaussianL2 :=
    indicatorConstLp 2 (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
      (measure_ne_top pointSourceStandardGaussian I) 1
  change 0 < ⟪e, φ⟫_ℝ
  rw [inner_gaussianL2_eq_integral]
  have he : ⇑e =ᵐ[pointSourceStandardGaussian] I.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hpos : 0 ≤ᵐ[pointSourceStandardGaussian] (fun x => e x * φ x) := by
    filter_upwards [he, hφ] with x hx hp
    exact mul_nonneg (hx.symm ▸ indicator_nonneg (fun _ _ => zero_le_one) x) hp.le
  refine (integral_pos_iff_support_of_nonneg_ae hpos ((Lp.memLp e).integrable_mul (Lp.memLp φ))).mpr ?_
  have hI : 0 < pointSourceStandardGaussian I := by
    have habs : (volume : Measure ℝ) ≪ pointSourceStandardGaussian :=
      ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero
    exact pos_iff_ne_zero.mpr (fun hz => (by simp [I, Real.volume_Icc] :
      (volume : Measure ℝ) I ≠ 0) (habs hz))
  apply hI.trans_le
  apply measure_mono_ae
  filter_upwards [he, hφ] with x hx hp hxI
  change e x * φ x ≠ 0
  have hxI' : x ∈ I := hxI
  rw [show e x = _ from hx, indicator_of_mem hxI', one_mul]
  exact hp.ne'

private theorem killedOperator_quadratic_ge_principal_projection {F : ℝ → ℝ}
    (hF : Measurable F) {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B)
    {ell : ℝ} {φ : GaussianL2} (hφ : ‖φ‖ = 1)
    (hEig : ∀ t : ℝ≥0, ouKilledL2Semigroup hF hFB t φ = Real.exp (-ell * (t : ℝ)) • φ)
    {u : ℝ} (hu : 0 < u) (e : GaussianL2) :
    Real.exp (-ell * u) * ⟪e, φ⟫_ℝ ^ 2 ≤ ⟪ouKilledL2Operator hF hFB hu e, e⟫_ℝ := by
  have hh : 0 < u / 2 := by positivity
  let S := ouKilledL2Operator hF hFB hh
  have hS : (S : GaussianL2 →ₗ[ℝ] GaussianL2).IsSymmetric :=
    (isSelfAdjoint_ouKilledL2Operator hF hFB hh).isSymmetric
  have he : S.comp S = ouKilledL2Operator hF hFB hu := by
    simpa only [add_halves] using ouKilledL2Operator_comp hF hFB hh hh
  have h := hEig (⟨u / 2, hh.le⟩ : ℝ≥0)
  have hφS : S φ = Real.exp (-ell * (u / 2)) • φ := by
    rw [ouKilledL2Semigroup_of_pos hF hFB (show 0 < ((⟨u / 2, hh.le⟩ : ℝ≥0) : ℝ) from hh)] at h
    exact h
  have hproj := norm_inner_le_norm (𝕜 := ℝ) (S e) φ
  rw [hφ, mul_one, Real.norm_eq_abs] at hproj
  have hs : ⟪S e, φ⟫_ℝ = Real.exp (-ell * (u / 2)) * ⟪e, φ⟫_ℝ := by
    have hhS : ⟪S e, φ⟫_ℝ = ⟪e, S φ⟫_ℝ := hS e φ
    rw [hhS, hφS, real_inner_smul_right]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hproj 2
  rw [sq_abs, hs, mul_pow, pow_two (Real.exp _), ← Real.exp_add] at hsq
  have hex : -ell * (u / 2) + -ell * (u / 2) = -ell * u := by ring
  rw [hex] at hsq
  have hSS : ⟪S (S e), e⟫_ℝ = ⟪S e, S e⟫_ℝ := hS (S e) e
  rw [← he, ContinuousLinearMap.comp_apply, hSS, real_inner_self_eq_norm_sq]
  exact hsq

/-- The killed kernel has matching compact-endpoint upper and lower
exponential bounds from its principal eigenvalue. -/
theorem ouKilledReferenceKernel_two_sided_compact {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {ell : ℝ} {φ : GaussianL2}
    (hφ : ‖φ‖ = 1) (hpos : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < φ x)
    (hEig : ∀ t : ℝ≥0, ouKilledL2Semigroup hF hFB t φ = Real.exp (-ell * (t : ℝ)) • φ)
    (hNorm : ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF hFB t‖ = Real.exp (-ell * (t : ℝ)))
    (R : ℝ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ r ≥ Real.log 4, ∀ x y,
      |x| ≤ R → |y| ≤ R → ouKilledReferenceKernel F B r x y ∈
        Icc (c * Real.exp (-ell * r)) (C * Real.exp (-ell * r)) := by
  let a : ℝ := 1 / 2
  have ha : 0 < a := by norm_num [a]
  let M := heatKernel (ouVariance a) 0 / heatKernel 1 R
  have hM : 0 < M := div_pos (heatKernel_pos (ouVariance_pos ha) _) (heatKernel_pos zero_lt_one _)
  obtain ⟨d, hd, hRect⟩ := ouKilledReferenceKernel_compact_lower hF hFB ha R
  let I := Icc (-1 : ℝ) 1
  let e : GaussianL2 := indicatorConstLp 2 (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
    (measure_ne_top pointSourceStandardGaussian I) 1
  have he : ⇑e =ᵐ[pointSourceStandardGaussian] I.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have heφ : 0 < ⟪e, φ⟫_ℝ := indicator_Icc_inner_pos hpos
  let c := d ^ 2 * ⟪e, φ⟫_ℝ ^ 2 * Real.exp ell
  let C := M ^ 2 * Real.exp ell
  refine ⟨c, by dsimp [c]; positivity, C, by dsimp [C]; positivity, fun r hr x y hx hy => ?_⟩
  have hlog : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (Real.exp_one_lt_d9.trans (by norm_num))
  let u := r - 1
  have hu : 0 < u := sub_pos.mpr (hlog.trans_le hr)
  let X := ouGaussianRow hF hFB ha x
  let Y := ouGaussianRow hF hFB ha y
  let T := ouKilledL2Operator hF hFB hu
  have hsplit : ouKilledReferenceKernel F B r x y = ⟪T Y, X⟫_ℝ := by
    have h := ouKilledReferenceKernel_eq_inner_split hF hFB ha hu ha x y
    convert h using 2
    dsimp [a, u]
    ring
  have hrow (z : ℝ) (hz : |z| ≤ R) :
      ∀ᵐ w ∂pointSourceStandardGaussian, (d • e) w ≤ ouGaussianRow hF hFB ha z w := by
    filter_upwards [Lp.coeFn_smul d e, he, ouGaussianRow_coe_ae hF hFB ha z] with w h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]
    by_cases hw : w ∈ I
    · rw [indicator_of_mem hw, mul_one]
      exact hRect z w (hz.trans (le_max_left R 1)) ((abs_le.mpr hw).trans (le_max_right R 1))
    · rw [indicator_of_notMem hw, mul_zero]
      exact killedKernel_nonneg hF hFB ha z w
  have h₀ : ∀ᵐ w ∂pointSourceStandardGaussian, 0 ≤ (d • e) w := by
    filter_upwards [Lp.coeFn_smul d e, he] with w h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
    exact mul_nonneg hd.le (indicator_nonneg (fun _ _ => zero_le_one) w)
  have hex : Real.exp (-ell * u) = Real.exp ell * Real.exp (-ell * r) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [u]
    ring
  rw [hsplit]
  constructor
  · have h₁ := killedOperator_inner_mono_nonneg hF hFB hu h₀ h₀ (hrow y hy) (hrow x hx)
    change ⟪T (d • e), d • e⟫_ℝ ≤ ⟪T Y, X⟫_ℝ at h₁
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq] at h₁
    have h₂ := killedOperator_quadratic_ge_principal_projection hF hFB hφ hEig hu e
    calc
      c * Real.exp (-ell * r) =
          d ^ 2 * (Real.exp (-ell * u) * ⟪e, φ⟫_ℝ ^ 2) := by
        dsimp [c]
        rw [hex]
        ring
      _ ≤ d ^ 2 * ⟪T e, e⟫_ℝ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg d)
      _ ≤ ⟪T Y, X⟫_ℝ := h₁
  · have hT : ‖T‖ = Real.exp (-ell * u) := by
      have h := hNorm (⟨u, hu.le⟩ : ℝ≥0)
      rwa [ouKilledL2Semigroup_of_pos hF hFB (show 0 < ((⟨u, hu.le⟩ : ℝ≥0) : ℝ) from hu)] at h
    calc
      ⟪T Y, X⟫_ℝ ≤ ‖T Y‖ * ‖X‖ := real_inner_le_norm _ _
      _ ≤ (‖T‖ * M) * M :=
        mul_le_mul ((T.le_opNorm Y).trans (mul_le_mul_of_nonneg_left
          (norm_ouGaussianRow_le_compact hF hFB ha hy) (norm_nonneg _)))
          (norm_ouGaussianRow_le_compact hF hFB ha hx) (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-ell * r) := by rw [hT, hex]; dsimp [C]; ring

/-- Compact-endpoint killed-kernel estimates for the actual infinite-strength
point-source profile, with the same exact exponent as its semigroup norm. -/
theorem exists_pointSourceProfile_two_sided_compact_kernel {d : ℝ}
    (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e) ∧
      ∃ hFB : (∀ x, F x ∈ Icc 0 B), ∃ ell : ℝ, ell ∈ Ioo (1 / 2) 1 ∧
        (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
        ∀ R : ℝ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ r ≥ Real.log 4, ∀ x y,
          |x| ≤ R → |y| ≤ R → ouKilledReferenceKernel F B r x y ∈
            Icc (c * Real.exp (-ell * r)) (C * Real.exp (-ell * r)) := by
  obtain ⟨B, hB, F, hF, hconv, hFB, ell, hell, hNorm⟩ :=
    exists_pointSourceProfile_principalExponent_between hd hd'
  obtain ⟨φ, hn, hp, hEig⟩ := exists_ouKilledL2Semigroup_common_top_eigenvector hF.continuous.measurable hFB
  have he (t : ℝ≥0) : ouKilledL2Semigroup hF.continuous.measurable hFB t φ =
      Real.exp (-ell * (t : ℝ)) • φ := by rw [hEig, hNorm]
  exact ⟨B, hB, F, hF.continuous, hconv, hFB, ell, hell, hNorm,
    ouKilledReferenceKernel_two_sided_compact hF.continuous.measurable hFB hn hp he hNorm⟩

end SBM
