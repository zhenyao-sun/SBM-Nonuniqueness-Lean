import SBM.OrnsteinUhlenbeckStrongContinuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpOrder

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace BoundedContinuousFunction

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_inv_smul_of_ne_zero {x : E} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem opNorm_le_of_unit_rayleigh_bound (T : E →L[ℝ] E)
    (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hunit : ∀ x, ‖x‖ = 1 → ⟪T x, x⟫_ℝ ≤ b) :
    ‖T‖ ≤ b := by
  have hquad (x : E) : ⟪T x, x⟫_ℝ ≤ b * ‖x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    have h := hunit (‖x‖⁻¹ • x) (norm_inv_smul_of_ne_zero hx)
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← pow_two, inv_pow, mul_comm, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ (sq_pos_of_ne_zero hn)).mp h
  have hunitNorm (x : E) (hx : ‖x‖ = 1) : ‖T x‖ ≤ b := by
    by_cases hTx : T x = 0
    · simpa [hTx] using hb
    let y := ‖T x‖⁻¹ • T x
    have hy : ‖y‖ = 1 := norm_inv_smul_of_ne_zero hTx
    have hxy : ⟪T x, y⟫_ℝ = ‖T x‖ := by
      dsimp [y]
      rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTx), one_mul]
    have hpol : ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ =
        4 * ⟪T x, y⟫_ℝ := by
      have hsym : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := (hT y x).trans (real_inner_comm (T x) y)
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hsym]
      ring
    have hlen : ‖x + y‖ ≤ 2 := (norm_add_le _ _).trans_eq (by rw [hx, hy]; norm_num)
    have hlenSq : ‖x + y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x + y)]
    have hbound := (hquad (x + y)).trans (mul_le_mul_of_nonneg_left hlenSq hb)
    linarith [hpos (x - y)]
  refine T.opNorm_le_bound hb fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hunitNorm (‖x‖⁻¹ • x) (norm_inv_smul_of_ne_zero hx)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    mul_comm, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ hn).mp h

/-- The norm of a nonzero compact symmetric operator with nonnegative quadratic form
is an eigenvalue. A sequence of unit vectors with Rayleigh forms approaching the norm
has vanishing eigenvector residual, so compactness supplies an actual unit eigenvector. -/
theorem exists_unit_eigenvector_opNorm_of_compact (T : E →L[ℝ] E)
    (hcompact : IsCompactOperator T) (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (hne : T ≠ 0) :
    ∃ x : E, ‖x‖ = 1 ∧ T x = ‖T‖ • x := by
  let c := ‖T‖
  have hc : 0 < c := norm_pos_iff.mpr hne
  let δ (n : ℕ) : ℝ := c * (1 / ((n : ℝ) + 1))
  have hδpos (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have hδle (n : ℕ) : δ n ≤ c := by
    apply mul_le_of_le_one_right hc.le
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    simp
  have hx (n : ℕ) : ∃ x : E, ‖x‖ = 1 ∧ c - δ n < ⟪T x, x⟫_ℝ := by
    by_contra! h
    have hn := opNorm_le_of_unit_rayleigh_bound T hT hpos (sub_nonneg.mpr (hδle n)) h
    change c ≤ c - δ n at hn
    linarith [hδpos n]
  choose x hnorm hRayleigh using hx
  have hTx (n : ℕ) : ‖T (x n)‖ ≤ c := by
    simpa only [hnorm, mul_one] using T.le_opNorm (x n)
  have hres (n : ℕ) : ‖T (x n) - c • x n‖ ^ 2 ≤ 2 * c * δ n := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      real_inner_smul_right, hnorm, mul_one]
    have hsq : ‖T (x n)‖ ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hTx n) _
    have hmul := mul_le_mul_of_nonneg_left (hRayleigh n).le hc.le
    nlinarith
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
  have hresLim : Tendsto (fun n => T (x n) - c • x n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => Real.sqrt (2 * c * δ n))
    · intro n
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hres n)
    · simpa only [mul_zero, Real.sqrt_zero] using (hδlim.const_mul (2 * c)).sqrt
  have hcompact' : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) :=
    hcompact.isCompact_closure_image_closedBall (f := (T : E →ₗ[ℝ] E)) 1
  obtain ⟨z, _, φ, hφ, hz⟩ := hcompact'.tendsto_subseq
    (x := fun n => T (x n)) fun n => subset_closure ⟨x n, by simp [Metric.mem_closedBall, hnorm], rfl⟩
  have hcseq : Tendsto (fun n => c • x (φ n)) atTop (𝓝 z) := by
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
      hz.sub (hresLim.comp hφ.tendsto_atTop)
  have hxseq : Tendsto (fun n => x (φ n)) atTop (𝓝 (c⁻¹ • z)) := by
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hcseq.const_smul c⁻¹
  refine ⟨c⁻¹ • z, ?_, ?_⟩
  · exact tendsto_nhds_unique hxseq.norm (by simpa only [hnorm] using tendsto_const_nhds)
  · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    exact tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hxseq) hz

/-- Each positive-time killed OU operator has a unit eigenvector at its strictly
positive operator norm. -/
theorem exists_ouKilledL2Operator_top_eigenvector {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) :
    let T := ouKilledL2Operator hF hFB ht
    0 < ‖T‖ ∧ ∃ f : GaussianL2, ‖f‖ = 1 ∧ T f = ‖T‖ • f := by
  let T := ouKilledL2Operator hF hFB ht
  have hne : T ≠ 0 := by
    let f := ouBoundedToLp (BoundedContinuousFunction.const ℝ (1 : ℝ))
    have hf : ∀ᵐ x ∂pointSourceStandardGaussian, f x = 1 := by
      simpa [f, ouBoundedToLp] using
        (BoundedContinuousFunction.coeFn_toLp 2 pointSourceStandardGaussian ℝ
          (BoundedContinuousFunction.const ℝ (1 : ℝ)))
    have hfne : f ≠ 0 := by
      intro he
      have hz : ∀ᵐ x ∂pointSourceStandardGaussian, f x = 0 := by
        rw [he]
        exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := pointSourceStandardGaussian)
      exact (Filter.Eventually.exists (hf.and hz)).elim fun _ hx => one_ne_zero (hx.1.symm.trans hx.2)
    have hpos := ouKilledL2Operator_pos_ae hF hFB ht hfne (hf.mono fun _ hx => by simp [hx])
    intro hz
    have hzero : ∀ᵐ x ∂pointSourceStandardGaussian, T f x = 0 := by
      rw [hz, ContinuousLinearMap.zero_apply]
      exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := pointSourceStandardGaussian)
    exact (Filter.Eventually.exists (hpos.and hzero)).elim fun _ hx => (ne_of_gt hx.1) hx.2
  exact ⟨norm_pos_iff.mpr hne,
    exists_unit_eigenvector_opNorm_of_compact T (isCompactOperator_ouKilledL2Operator hF hFB ht)
      (isSelfAdjoint_ouKilledL2Operator hF hFB ht).isSymmetric
      (ouKilledL2Operator_quadratic_nonneg hF hFB ht) hne⟩

private theorem integral_gaussian_pos_of_ae_pos {g : ℝ → ℝ}
    (hg : Integrable g pointSourceStandardGaussian)
    (hp : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < g x) :
    0 < ∫ x, g x ∂pointSourceStandardGaussian := by
  refine (integral_pos_iff_support_of_nonneg_ae (hp.mono fun x hx => hx.le) hg).mpr ?_
  have hm : pointSourceStandardGaussian univ ≤ pointSourceStandardGaussian (Function.support g) :=
    measure_mono_ae (hp.mono fun _ hx _ => ne_of_gt hx)
  exact (by simp : 0 < pointSourceStandardGaussian univ).trans_le hm

/-- A top eigenvector of a killed OU operator is almost everywhere of one sign.
If a vector had both signs, its absolute value would be mapped strictly above
the absolute value of its image, contradicting the operator norm. -/
theorem ouKilledL2Operator_top_eigenvector_oneSign {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t)
    {f : GaussianL2}
    (he : ouKilledL2Operator hF hFB ht f = ‖ouKilledL2Operator hF hFB ht‖ • f) :
    (∀ᵐ x ∂pointSourceStandardGaussian, 0 ≤ f x) ∨
      (∀ᵐ x ∂pointSourceStandardGaussian, f x ≤ 0) := by
  by_contra! h
  let T := ouKilledL2Operator hF hFB ht
  let c := ‖T‖
  let g : GaussianL2 := |f|
  have hg : ∀ᵐ x ∂pointSourceStandardGaussian, g x = |f x| := Lp.coeFn_abs f
  have hre (ε : ℝ) :
      ∀ᵐ x ∂pointSourceStandardGaussian, (g + ε • f) x = |f x| + ε * f x := by
    filter_upwards [Lp.coeFn_add g (ε • f), Lp.coeFn_smul ε f, hg] with x ha hb hc
    simp only [ha, hb, hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hg₁ : g + (1 : ℝ) • f ≠ 0 := by
    intro hz
    apply h.2
    have hzero := hre 1
    rw [hz] at hzero
    filter_upwards [hzero, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := pointSourceStandardGaussian)]
      with x hx hx₀
    change _ = (0 : ℝ) at hx₀
    linarith [abs_nonneg (f x)]
  have hg₂ : g + (-1 : ℝ) • f ≠ 0 := by
    intro hz
    apply h.1
    have hzero := hre (-1)
    rw [hz] at hzero
    filter_upwards [hzero, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := pointSourceStandardGaussian)]
      with x hx hx₀
    change _ = (0 : ℝ) at hx₀
    linarith [abs_nonneg (f x)]
  have h₁ := ouKilledL2Operator_pos_ae hF hFB ht hg₁
    ((hre 1).mono fun x hx => by
      change (0 : ℝ) ≤ (g + (1 : ℝ) • f) x
      rw [hx, one_mul]
      linarith [neg_abs_le (f x)])
  have h₂ := ouKilledL2Operator_pos_ae hF hFB ht hg₂
    ((hre (-1)).mono fun x hx => by
      change (0 : ℝ) ≤ (g + (-1 : ℝ) • f) x
      rw [hx, neg_one_mul]
      linarith [le_abs_self (f x)])
  change T f = c • f at he
  have hin (ε : ℝ) :
      ∀ᵐ x ∂pointSourceStandardGaussian, T (g + ε • f) x = T g x + ε * (c * f x) := by
    rw [map_add, map_smul, he]
    filter_upwards [Lp.coeFn_add (T g) (ε • (c • f)), Lp.coeFn_smul ε (c • f),
      Lp.coeFn_smul c f] with x hx hε hc
    simp only [hx, hε, hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hstrict : ∀ᵐ x ∂pointSourceStandardGaussian, c * g x < T g x := by
    filter_upwards [h₁, h₂, hin 1, hin (-1), hg] with x hx₁ hx₂ he₁ he₂ hxg
    have hp₁ : 0 < T (g + (1 : ℝ) • f) x := hx₁
    have hp₂ : 0 < T (g + (-1 : ℝ) • f) x := hx₂
    rw [he₁, one_mul] at hp₁
    rw [he₂, neg_one_mul] at hp₂
    rw [hxg, ← abs_of_nonneg (show 0 ≤ c from norm_nonneg T), ← abs_mul]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hnorm : ‖T g‖ ^ 2 ≤ ‖c • g‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg T)]
    exact T.le_opNorm g
  have hsq : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < (T g x) ^ 2 - ((c • g) x) ^ 2 := by
    filter_upwards [hstrict, hg, Lp.coeFn_smul c g] with x hx hxg hc
    change ((c • g) x) = c * g x at hc
    rw [hc]
    have hgc : 0 ≤ c * g x := mul_nonneg (norm_nonneg T) (hxg ▸ abs_nonneg (f x))
    exact sub_pos.mpr (pow_lt_pow_left₀ hx hgc (by decide : 2 ≠ 0))
  have hp := integral_gaussian_pos_of_ae_pos
    ((Lp.memLp (T g)).integrable_sq.sub ((Lp.memLp (c • g)).integrable_sq)) hsq
  change 0 < ∫ x, (T g x) ^ 2 - ((c • g) x) ^ 2 ∂pointSourceStandardGaussian at hp
  rw [integral_sub (Lp.memLp (T g)).integrable_sq (Lp.memLp (c • g)).integrable_sq,
    ← gaussianL2_norm_sq, ← gaussianL2_norm_sq] at hp
  linarith

private theorem ouKilledL2Operator_top_eigenvector_strict_of_nonneg {F : ℝ → ℝ}
    (hF : Measurable F) {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t)
    {g : GaussianL2} (hne : g ≠ 0)
    (he : ouKilledL2Operator hF hFB ht g = ‖ouKilledL2Operator hF hFB ht‖ • g)
    (h₀ : ∀ᵐ x ∂pointSourceStandardGaussian, 0 ≤ g x) :
    ∀ᵐ x ∂pointSourceStandardGaussian, 0 < g x := by
  let T := ouKilledL2Operator hF hFB ht
  have h := ouKilledL2Operator_pos_ae hF hFB ht hne h₀
  change T g = ‖T‖ • g at he
  change ∀ᵐ x ∂pointSourceStandardGaussian, 0 < T g x at h
  rw [he] at h
  filter_upwards [h, Lp.coeFn_smul ‖T‖ g] with x hx heq
  change (‖T‖ • g) x = ‖T‖ * g x at heq
  rw [heq] at hx
  exact pos_of_mul_pos_right hx (norm_nonneg T)

/-- Every positive-time killed OU operator has a strictly positive unit
eigenvector at its operator norm. -/
theorem exists_ouKilledL2Operator_positive_top_eigenvector {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) :
    let T := ouKilledL2Operator hF hFB ht
    ∃ f : GaussianL2, ‖f‖ = 1 ∧ T f = ‖T‖ • f ∧
      (∀ᵐ x ∂pointSourceStandardGaussian, 0 < f x) := by
  let T := ouKilledL2Operator hF hFB ht
  obtain ⟨_, f, hf, he⟩ := exists_ouKilledL2Operator_top_eigenvector hF hFB ht
  have hpos (g : GaussianL2) (hg : ‖g‖ = 1) (he' : T g = ‖T‖ • g) :=
    ouKilledL2Operator_top_eigenvector_strict_of_nonneg hF hFB ht
      (show g ≠ 0 from fun hz => by simp [hz] at hg) he'
  rcases ouKilledL2Operator_top_eigenvector_oneSign hF hFB ht he with h | h
  · exact ⟨f, hf, he, hpos f hf he h⟩
  have hf' : ‖-f‖ = 1 := (norm_neg f).trans hf
  have he' : T (-f) = ‖T‖ • (-f) := by rw [map_neg, he, smul_neg]
  refine ⟨-f, hf', he', hpos (-f) hf' he' ?_⟩
  filter_upwards [h, Lp.coeFn_neg f] with x hx heq
  exact heq.symm ▸ neg_nonneg.mpr hx

private theorem gaussianL2_inner_pos_of_ae_pos {f g : GaussianL2}
    (hf : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < f x)
    (hg : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < g x) :
    0 < ⟪f, g⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_gaussian_pos_of_ae_pos (L2.integrable_inner f g)
    (hf.mp (hg.mono fun x h₁ h₂ => by
      simpa [RCLike.inner_apply] using mul_pos h₁ h₂))

/-- The top eigenspace of a killed OU operator is generated by any positive
unit top eigenvector. -/
theorem ouKilledL2Operator_top_eigenvector_eq_smul {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t)
    {f g : GaussianL2} (hf : ‖f‖ = 1)
    (hfp : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < f x)
    (hef : ouKilledL2Operator hF hFB ht f = ‖ouKilledL2Operator hF hFB ht‖ • f)
    (heg : ouKilledL2Operator hF hFB ht g = ‖ouKilledL2Operator hF hFB ht‖ • g) :
    g = ⟪g, f⟫_ℝ • f := by
  let T := ouKilledL2Operator hF hFB ht
  let k := ⟪g, f⟫_ℝ
  let w := g - k • f
  have he : T w = ‖T‖ • w := by
    change T f = ‖T‖ • f at hef
    change T g = ‖T‖ • g at heg
    rw [show w = g - k • f from rfl, map_sub, map_smul, heg, hef, smul_sub, smul_comm k ‖T‖]
  have horth : ⟪w, f⟫_ℝ = 0 := by
    rw [show w = g - k • f from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hf]
    simp [k]
  suffices w = 0 from sub_eq_zero.mp this
  by_contra hw
  rcases ouKilledL2Operator_top_eigenvector_oneSign hF hFB ht he with h | h
  · exact (gaussianL2_inner_pos_of_ae_pos
      (ouKilledL2Operator_top_eigenvector_strict_of_nonneg hF hFB ht hw he h) hfp).ne' horth
  have hneg : ∀ᵐ x ∂pointSourceStandardGaussian, 0 ≤ (-w) x := by
    filter_upwards [h, Lp.coeFn_neg w] with x hx heq
    exact heq.symm ▸ neg_nonneg.mpr hx
  have he' : T (-w) = ‖T‖ • (-w) := by rw [map_neg, he, smul_neg]
  have hpos := gaussianL2_inner_pos_of_ae_pos
    (ouKilledL2Operator_top_eigenvector_strict_of_nonneg hF hFB ht (neg_ne_zero.mpr hw) he' hneg) hfp
  rw [inner_neg_left, horth, neg_zero] at hpos
  exact (lt_irrefl 0) hpos

/-- There is one strictly positive unit vector that simultaneously attains
the operator norm as an eigenvalue at every nonnegative time. -/
theorem exists_ouKilledL2Semigroup_common_top_eigenvector {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) :
    ∃ f : GaussianL2, ‖f‖ = 1 ∧ (∀ᵐ x ∂pointSourceStandardGaussian, 0 < f x) ∧
      ∀ t, ouKilledL2Semigroup hF hFB t f = ‖ouKilledL2Semigroup hF hFB t‖ • f := by
  let T := ouKilledL2Semigroup hF hFB
  obtain ⟨f, hf, he, hp⟩ := exists_ouKilledL2Operator_positive_top_eigenvector hF hFB zero_lt_one
  have hT₁ : T 1 = ouKilledL2Operator hF hFB zero_lt_one :=
    ouKilledL2Semigroup_of_pos hF hFB (by norm_num)
  have he₁ : T 1 f = ‖T 1‖ • f := by rw [hT₁, he]
  refine ⟨f, hf, hp, fun t => ?_⟩
  change T t f = ‖T t‖ • f
  have hcomm : (T 1).comp (T t) = (T t).comp (T 1) := by
    dsimp only [T]
    rw [← ouKilledL2Semigroup_add, add_comm, ouKilledL2Semigroup_add]
  have heg : T 1 (T t f) = ‖T 1‖ • T t f := by
    calc
      _ = T t (T 1 f) := DFunLike.congr_fun hcomm f
      _ = _ := by rw [he₁, map_smul]
  rw [hT₁] at heg
  have hmultiple := ouKilledL2Operator_top_eigenvector_eq_smul hF hFB zero_lt_one hf hp he heg
  rcases eq_or_lt_of_le t.2 with h | ht
  · have ht : t = 0 := Subtype.ext h.symm
    rw [ht, show T 0 = ContinuousLinearMap.id ℝ GaussianL2 from ouKilledL2Semigroup_zero hF hFB]
    have hid := ContinuousLinearMap.norm_id_of_nontrivial_seminorm
      (𝕜 := ℝ) (E := GaussianL2) ⟨f, by rw [hf]; norm_num⟩
    rw [ContinuousLinearMap.id_apply, hid, one_smul]
  let Tt := ouKilledL2Operator hF hFB ht
  obtain ⟨g, _, he₂, hp₂⟩ := exists_ouKilledL2Operator_positive_top_eigenvector hF hFB ht
  have ht' : T t = Tt := ouKilledL2Semigroup_of_pos hF hFB ht
  have hl : ⟪f, g⟫_ℝ ≠ 0 := (gaussianL2_inner_pos_of_ae_pos hp hp₂).ne'
  have hsym := (isSelfAdjoint_ouKilledL2Operator hF hFB ht).isSymmetric f g
  change ⟪Tt f, g⟫_ℝ = ⟪f, Tt g⟫_ℝ at hsym
  change Tt g = ‖Tt‖ • g at he₂
  rw [← ht'] at he₂
  rw [← ht', hmultiple, he₂, real_inner_smul_left, real_inner_smul_right] at hsym
  rw [hmultiple, mul_right_cancel₀ hl hsym]

end SBM
