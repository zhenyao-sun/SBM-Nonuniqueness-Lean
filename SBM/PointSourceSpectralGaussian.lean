import SBM.PointSourceMild

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SBM

/-- The spectral proof uses the standard Gaussian reference measure. -/
noncomputable def pointSourceStandardGaussian : Measure ℝ := gaussianReal 0 1

private theorem map_sqrt_mul_standardGaussian {v : ℝ} (hv : 0 < v) :
    Measure.map (fun x : ℝ => Real.sqrt v * x) pointSourceStandardGaussian =
      gaussianReal 0 ⟨v, hv.le⟩ := by
  rw [pointSourceStandardGaussian, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact Subtype.ext (Real.sq_sqrt hv.le)

/-- Gaussian convolution against the standard Gaussian after the spatial
rescaling used in the killed evolution. -/
theorem integral_heatKernel_scaled_standardGaussian {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (z : ℝ) :
    (∫ x, heatKernel t (z - Real.sqrt v * x) ∂pointSourceStandardGaussian) =
      heatKernel (t + v) z := by
  let F : ℝ → ℝ := fun x => heatKernel t (z - x)
  have hF : Measurable F :=
    ((continuous_heatKernel ht).comp
      (show Continuous (fun x : ℝ => z - x) by fun_prop)).measurable
  have hm : Measurable (fun x : ℝ => Real.sqrt v * x) := measurable_const.mul measurable_id
  have hzero : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact hv.ne' (congrArg (fun r : ℝ≥0 => (r : ℝ)) h)
  calc
    _ = ∫ x, F x ∂Measure.map (fun x : ℝ => Real.sqrt v * x) pointSourceStandardGaussian :=
      (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x, F x ∂gaussianReal 0 ⟨v, hv.le⟩ := by rw [map_sqrt_mul_standardGaussian hv]
    _ = ∫ x, heatKernel t (z - x) * heatKernel v (x - 0) := by
      rw [integral_gaussianReal_eq_integral_smul hzero]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        have h := heatKernel_sub_eq_gaussianPDFReal hv 0 x
        rw [show (0 : ℝ) - x = -(x - 0) by ring, heatKernel_neg] at h
        dsimp [F]
        rw [← h, mul_comm]
    _ = _ := by simpa only [sub_zero] using integral_heatKernel_mul_heatKernel ht hv z (0 : ℝ)

/-- Exact Gaussian square factor in the last-half-step Cauchy–Schwarz bound
for the killed heat kernel. -/
theorem integral_sq_lastHalfHeatKernel_standardGaussian {s : ℝ} (hs : 0 < s) (z : ℝ) :
    (∫ x, heatKernel (s / 2) (z - Real.sqrt (s / 2) * x) ^ 2
      ∂pointSourceStandardGaussian) = heatKernel s 0 * heatKernel (3 * s / 4) z := by
  have hhalf : 0 < s / 2 := by positivity
  simp_rw [heatKernel_sq_eq hhalf, integral_const_mul]
  rw [integral_heatKernel_scaled_standardGaussian (by positivity) hhalf,
    show 2 * (s / 2) = s by ring, show s / 2 / 2 + s / 2 = 3 * s / 4 by ring]

private theorem heatKernel_zero_eq_invSqrt {r : ℝ} (hr : 0 < r) :
    heatKernel r 0 = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹ := by
  simp only [heatKernel, if_pos hr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [Real.sqrt_mul (by positivity), mul_inv_rev, mul_comm]

/-- Exact accumulated bound for the free potential (q p_r(0)) before
time (q^{-2}), the starting slab of the archived lower comparison. -/
theorem integral_freePointSource_sup_early {q : ℝ} (hq : 0 < q) :
    (∫ r in Ioo 0 ((q ^ 2)⁻¹), q * heatKernel r 0) = 2 / Real.sqrt (2 * Real.pi) := by
  have hT : 0 ≤ (q ^ 2)⁻¹ := by positivity
  calc
    _ = ∫ r in Ioo 0 ((q ^ 2)⁻¹),
        (q * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.sqrt r)⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      rw [heatKernel_zero_eq_invSqrt hr.1, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, integral_invSqrt_pos hT, Real.sqrt_inv, Real.sqrt_sq hq.le]
      field_simp [hq.ne']

/-- An integrable time majorant of the point-source potential, with the
exact early-time total used in the killed-kernel comparison. -/
theorem IsPointSourceLimit.exists_early_potential_majorant {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hq : 0 < q) :
    ∃ m : ℝ → ℝ, IntegrableOn m (Ioo 0 ((q ^ 2)⁻¹)) ∧
      (∀ r ∈ Ioo 0 ((q ^ 2)⁻¹), ∀ x, u (r, x) ≤ m r) ∧
        (∫ r in Ioo 0 ((q ^ 2)⁻¹), m r) = 2 / Real.sqrt (2 * Real.pi) := by
  refine ⟨fun r => q * heatKernel r 0, ?_, ?_, integral_freePointSource_sup_early hq⟩
  · have h := (integrableOn_invSqrt_pos (show 0 ≤ (q ^ 2)⁻¹ by positivity)).const_mul
      (q * (Real.sqrt (2 * Real.pi))⁻¹)
    refine h.congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
    dsimp only
    rw [heatKernel_zero_eq_invSqrt hr.1, mul_assoc]
  · intro r hr x
    exact (hu.2.1 r hr.1 x).2.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr.1 _) hq.le)

/-- Relative Gaussian density used at the start of the spectral comparison. -/
noncomputable def pointSourceRelativeGaussian (m v x : ℝ) : ℝ :=
  heatKernel v (x - m) / heatKernel 1 x

private theorem relativeGaussian_square_majorant :
    ∃ C > (0 : ℝ), ∀ {m v : ℝ}, |m| ≤ 1 → 1 / 2 ≤ v → v ≤ 1 → ∀ x,
      heatKernel 1 x * pointSourceRelativeGaussian m v x ^ 2 ≤ C * heatKernel 2 x := by
  let A := (Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ ^ 2
  let C := A * Real.exp 3 * Real.sqrt (2 * Real.pi * 2)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m v hm hv₀ hv₁ x
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hv₀
  have hm₂ : m ^ 2 ≤ 1 := by
    rw [← sq_abs m]
    simpa using pow_le_pow_left₀ (abs_nonneg m) hm 2
  have hsquare : (3 / 4 : ℝ) * x ^ 2 - 3 * m ^ 2 ≤ (x - m) ^ 2 := by
    nlinarith [sq_nonneg (x / 2 - 2 * m)]
  have hexp : -(x - m) ^ 2 / v + x ^ 2 / 2 ≤ 3 - x ^ 2 / 4 := by
    have hf : (x - m) ^ 2 ≤ (x - m) ^ 2 / v := by
      simpa only [div_one] using div_le_div_of_nonneg_left (sq_nonneg (x - m)) hv hv₁
    rw [neg_div]
    linarith
  have hnorm : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv₀ (by positivity)))
  have hnorm₂ : Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi * v))⁻¹ ^ 2 ≤ A :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 2) (by positivity)
  have heq : heatKernel 1 x * pointSourceRelativeGaussian m v x ^ 2 =
      (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi * v))⁻¹ ^ 2) *
        Real.exp (-(x - m) ^ 2 / v + x ^ 2 / 2) := by
    simp only [pointSourceRelativeGaussian, heatKernel, if_pos hv, if_pos one_pos, mul_one]
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have he : Real.exp (-(x - m) ^ 2 / v + x ^ 2 / 2) =
        (Real.exp (-(x - m) ^ 2 / (2 * v))) ^ 2 / Real.exp (-(x ^ 2) / 2) := by
      rw [pow_two (Real.exp (-(x - m) ^ 2 / (2 * v))), ← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    rw [he]
    field_simp [hs, Real.exp_ne_zero]
  rw [heq]
  calc
    _ ≤ A * Real.exp (3 - x ^ 2 / 4) :=
      mul_le_mul hnorm₂ (Real.exp_le_exp.mpr hexp) (by positivity) hA.le
    _ = _ := by
      rw [heatKernel, if_pos (by norm_num : (0 : ℝ) < 2), Real.exp_sub]
      have he : (4 : ℝ) = 2 * 2 := by norm_num
      rw [he, neg_div, Real.exp_neg, div_eq_mul_inv]
      dsimp [C]
      have hs : Real.sqrt (2 * Real.pi * 2) ≠ 0 := by positivity
      field_simp [hs]

/-- Uniform (L^2(pi)) control of Gaussian relative densities with mean
in ([-1,1]) and variance in ([1/2,1]), the initial norms in the spectral
killed-kernel argument. -/
theorem exists_relativeGaussian_uniform_L2 :
    ∃ C > (0 : ℝ), ∀ {m v : ℝ}, |m| ≤ 1 → 1 / 2 ≤ v → v ≤ 1 →
      Integrable (fun x => pointSourceRelativeGaussian m v x ^ 2) pointSourceStandardGaussian ∧
        (∫ x, pointSourceRelativeGaussian m v x ^ 2 ∂pointSourceStandardGaussian) ≤ C := by
  obtain ⟨C, hC, hdom⟩ := relativeGaussian_square_majorant
  have h2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨C, hC, ?_⟩
  intro m v hm hv₀ hv₁
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hv₀
  have hprod (x : ℝ) : gaussianPDFReal 0 1 x = heatKernel 1 x := by
    have h := heatKernel_sub_eq_gaussianPDFReal (t := 1) (by norm_num) 0 x
    simpa only [zero_sub, heatKernel_neg] using h.symm
  have hM : Measurable (fun x => heatKernel 1 x * pointSourceRelativeGaussian m v x ^ 2) := by
    have hk : Measurable (heatKernel 1) := (continuous_heatKernel (by norm_num)).measurable
    have hk' : Measurable (fun x : ℝ => heatKernel v (x - m)) :=
      ((continuous_heatKernel hv).comp (show Continuous (fun x : ℝ => x - m) by fun_prop)).measurable
    exact hk.mul ((hk'.div hk).pow_const _)
  have hG (x : ℝ) : 0 ≤ heatKernel 1 x * pointSourceRelativeGaussian m v x ^ 2 :=
    mul_nonneg (heatKernel_nonneg _ _) (sq_nonneg _)
  have hbase : Integrable (heatKernel 2) := by
    have h := integrable_heatKernel_sub h2 0
    simpa only [zero_sub, heatKernel_neg] using h
  have hi : Integrable (fun x => heatKernel 1 x * pointSourceRelativeGaussian m v x ^ 2) :=
    (hbase.const_mul C).mono' hM.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hG x)]
      exact hdom hm hv₀ hv₁ x)
  constructor
  · rw [pointSourceStandardGaussian, gaussianReal_of_var_ne_zero _ (by norm_num),
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa only [gaussianPDF, hprod, ENNReal.toReal_ofReal (heatKernel_nonneg _ _), smul_eq_mul] using hi
  · rw [pointSourceStandardGaussian, integral_gaussianReal_eq_integral_smul (by norm_num)]
    simp_rw [hprod, smul_eq_mul]
    calc
      _ ≤ ∫ x, C * heatKernel 2 x := integral_mono hi (hbase.const_mul C) (hdom hm hv₀ hv₁)
      _ = _ := by
        have hmass : (∫ x, heatKernel 2 x) = 1 := by
          simpa only [zero_sub, heatKernel_neg] using integral_heatKernel_sub h2 0
        rw [integral_const_mul, hmass, mul_one]

/-- The final free convolution from a Gaussian-space (L^2) state has the
explicit spatial Gaussian factor in the archived Cauchy–Schwarz step. -/
theorem abs_integral_lastHalfHeatKernel_mul_le {s : ℝ} (hs : 0 < s) (z : ℝ)
    {f : ℝ → ℝ} (hf : MemLp f 2 pointSourceStandardGaussian) :
    |∫ x, heatKernel (s / 2) (z - Real.sqrt (s / 2) * x) * f x ∂pointSourceStandardGaussian| ≤
      Real.sqrt (heatKernel s 0 * heatKernel (3 * s / 4) z) *
        Real.sqrt (∫ x, f x ^ 2 ∂pointSourceStandardGaussian) := by
  let K : ℝ → ℝ := fun x => heatKernel (s / 2) (z - Real.sqrt (s / 2) * x)
  let π := pointSourceStandardGaussian
  haveI : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  have hhalf : 0 < s / 2 := by positivity
  have hcont : Continuous K := (continuous_heatKernel hhalf).comp (by fun_prop)
  have hK : MemLp K 2 π := MemLp.of_bound hcont.aestronglyMeasurable (heatKernel (s / 2) 0)
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero hhalf _)
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hHolder :=
    integral_mul_le_Lp_mul_Lq_of_nonneg (μ := π) hconj
      (ae_of_all _ fun x => heatKernel_nonneg (s / 2) (z - Real.sqrt (s / 2) * x))
      (ae_of_all _ fun x => abs_nonneg (f x))
      (show MemLp K (ENNReal.ofReal (2 : ℝ)) π from by simpa using hK)
      (show MemLp (fun x => |f x|) (ENNReal.ofReal (2 : ℝ)) π from by simpa using hf.abs)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs] at hHolder
  change |∫ x, K x * f x ∂π| ≤ _
  calc
    _ ≤ ∫ x, |K x * f x| ∂π := abs_integral_le_integral_abs
    _ = ∫ x, K x * |f x| ∂π := by
      have hK₀ (x : ℝ) : 0 ≤ K x := heatKernel_nonneg _ _
      simp_rw [abs_mul, abs_of_nonneg (hK₀ _)]
    _ ≤ _ := by
      rw [← integral_sq_lastHalfHeatKernel_standardGaussian hs z]
      exact hHolder

/-- Gaussian decay with exponent greater than one quarter gives Gaussian
(L^2) integrability of the relative density at time one. -/
theorem memLp_relativeProfile_of_gaussianBarrier {F : ℝ → ℝ} (hF : Measurable F)
    {C d : ℝ} (hd : 1 / 4 < d)
    (hbound : ∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x) :
    MemLp (fun x => F x / heatKernel 1 x) 2 pointSourceStandardGaussian := by
  let k := 2 * d - 1 / 2
  have hk : 0 < k := by dsimp [k]; linarith
  have hπ : Measurable (heatKernel 1) := (continuous_heatKernel (by norm_num)).measurable
  apply (memLp_two_iff_integrable_sq (hF.div hπ).aestronglyMeasurable).mpr
  rw [pointSourceStandardGaussian, gaussianReal_of_var_ne_zero _ (by norm_num),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hprod (x : ℝ) : gaussianPDFReal 0 1 x = heatKernel 1 x := by
    have h := heatKernel_sub_eq_gaussianPDFReal (t := 1) (by norm_num) 0 x
    simpa only [zero_sub, heatKernel_neg] using h.symm
  simp_rw [gaussianPDF, hprod, ENNReal.toReal_ofReal (heatKernel_nonneg _ _), smul_eq_mul]
  let A := C ^ 2 * Real.sqrt (2 * Real.pi)
  refine ((integrable_exp_neg_mul_sq hk).const_mul A).mono'
    (hπ.mul ((hF.div hπ).pow_const 2)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (sq_nonneg _))]
  have hp : 0 < heatKernel 1 x := heatKernel_pos zero_lt_one _
  have hsq : F x ^ 2 ≤ pointSourceGaussianBarrier C d 1 x ^ 2 :=
    pow_le_pow_left₀ (hbound x).1 (hbound x).2 _
  calc
    _ = F x ^ 2 / heatKernel 1 x := by field_simp [hp.ne']
    _ ≤ pointSourceGaussianBarrier C d 1 x ^ 2 / heatKernel 1 x :=
      div_le_div_of_nonneg_right hsq hp.le
    _ = _ := by
      rw [pointSourceGaussianBarrier, heatKernel, if_pos one_pos]
      simp only [div_one, mul_one, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      have he : Real.exp (-k * x ^ 2) =
          Real.exp (-d * x ^ 2 + -d * x ^ 2) / Real.exp (-(x ^ 2) / 2) := by
        rw [← Real.exp_sub]
        dsimp [k]
        congr 1
        ring
      rw [he]
      dsimp [A]
      field_simp [hne, Real.exp_ne_zero]

end SBM
