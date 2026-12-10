import SBM.PointSourceOUCompact

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SBM

/-- The mean multiplier of the Ornstein–Uhlenbeck transition. -/
noncomputable def ouMean (t : ℝ) : ℝ := Real.exp (-(t / 2))

/-- The variance of the Ornstein–Uhlenbeck transition. -/
noncomputable def ouVariance (t : ℝ) : ℝ := 1 - Real.exp (-t)

/-- The Ornstein–Uhlenbeck transition density with respect to Lebesgue measure. -/
noncomputable def ouDensity (t x y : ℝ) : ℝ :=
  heatKernel (ouVariance t) (y - ouMean t * x)

theorem ouMean_pos (t : ℝ) : 0 < ouMean t := Real.exp_pos _

theorem ouMean_add (s t : ℝ) : ouMean (s + t) = ouMean s * ouMean t := by
  unfold ouMean
  rw [← Real.exp_add]
  congr 1
  ring

theorem ouVariance_pos {t : ℝ} (ht : 0 < t) : 0 < ouVariance t :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

theorem ouVariance_eq_one_sub_sq (t : ℝ) : ouVariance t = 1 - ouMean t ^ 2 := by
  unfold ouVariance ouMean
  rw [pow_two, ← Real.exp_add, show -(t / 2) + -(t / 2) = -t by ring]

theorem ouVariance_add (s t : ℝ) :
    ouVariance (s + t) = ouVariance s * ouMean t ^ 2 + ouVariance t := by
  simp only [ouVariance_eq_one_sub_sq, ouMean_add]
  ring

theorem freeOUReferenceKernel_eq_density (t x y : ℝ) :
    freeOUReferenceKernel t x y = ouDensity t x y / heatKernel 1 y := rfl

theorem measurable_ouDensity : Measurable (fun p : ℝ × ℝ × ℝ =>
    ouDensity p.1 p.2.1 p.2.2) := by
  have hk : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    · fun_prop
    · exact measurable_const
  unfold ouDensity ouVariance ouMean
  have hm : Measurable (fun p : ℝ × ℝ × ℝ =>
      (1 - Real.exp (-p.1), p.2.2 - Real.exp (-(p.1 / 2)) * p.2.1)) := by fun_prop
  exact hk.comp hm

theorem measurable_freeOUReferenceKernel : Measurable (fun p : ℝ × ℝ × ℝ =>
    freeOUReferenceKernel p.1 p.2.1 p.2.2) := by
  simp only [freeOUReferenceKernel_eq_density]
  exact measurable_ouDensity.div ((continuous_heatKernel zero_lt_one).measurable.comp
    (measurable_snd.comp measurable_snd))

theorem integral_ouDensity {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, ouDensity t x y) = 1 := by
  simp_rw [ouDensity, ← heatKernel_neg _ (_ - _), neg_sub]
  exact integral_heatKernel_sub (ouVariance_pos ht) _

/-- Spatial scaling of a Gaussian density with positive variance. -/
theorem heatKernel_sq_scale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (z : ℝ) :
    heatKernel t z = a * heatKernel (t * a ^ 2) (a * z) := by
  have hta : 0 < t * a ^ 2 := by positivity
  have hr : Real.sqrt (2 * Real.pi * t * a ^ 2) = Real.sqrt (2 * Real.pi * t) * a := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
  have he : -(a * z) ^ 2 / (2 * (t * a ^ 2)) = -(z ^ 2) / (2 * t) := by
    field_simp [ha.ne', ht.ne']

  rw [heatKernel, if_pos ht, heatKernel, if_pos hta, he,
    show 2 * Real.pi * (t * a ^ 2) = 2 * Real.pi * t * a ^ 2 by ring, hr]
  field_simp [ha.ne']

/-- The free OU density composes at positive increments. -/
theorem integral_ouDensity_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ z, ouDensity s x z * ouDensity t z y) = ouDensity (s + t) x y := by
  let a := ouMean t
  let v := ouVariance s * a ^ 2
  have ha : 0 < a := ouMean_pos t
  have hv : 0 < v := mul_pos (ouVariance_pos hs) (sq_pos_of_pos ha)
  let g : ℝ → ℝ := fun w =>
    heatKernel (ouVariance t) (y - w) * heatKernel v (w - a * (ouMean s * x))
  calc
    _ = ∫ z, a * g (a * z) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        unfold ouDensity g
        change heatKernel (ouVariance s) (z - ouMean s * x) *
          heatKernel (ouVariance t) (y - a * z) = _
        rw [heatKernel_sq_scale ha (ouVariance_pos hs),
          show a * (z - ouMean s * x) = a * z - a * (ouMean s * x) by ring]
        ring
    _ = ∫ w, g w := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
      field_simp [ha.ne']
    _ = _ := by
      unfold g ouDensity
      rw [integral_heatKernel_mul_heatKernel (ouVariance_pos ht) hv,
        ouVariance_add, ouMean_add, add_comm (ouVariance t),
        show a * (ouMean s * x) = ouMean s * a * x by ring]

/-- Detailed balance for OU with respect to the standard Gaussian density. -/
theorem ouDensity_detailedBalance {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    heatKernel 1 x * ouDensity t x y = heatKernel 1 y * ouDensity t y x := by
  let a := ouMean t
  let v := ouVariance t
  have hv : 0 < v := ouVariance_pos ht
  have hav : v = 1 - a ^ 2 := ouVariance_eq_one_sub_sq t
  have he : -(x ^ 2) / (2 * 1) + -(y - a * x) ^ 2 / (2 * v) =
      -(y ^ 2) / (2 * 1) + -(x - a * y) ^ 2 / (2 * v) := by
    field_simp [hv.ne']
    rw [hav]
    ring
  change heatKernel 1 x * heatKernel v (y - a * x) =
    heatKernel 1 y * heatKernel v (x - a * y)
  simp only [heatKernel, if_pos zero_lt_one, if_pos hv]
  calc
    _ = (Real.sqrt (2 * Real.pi * 1))⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(x ^ 2) / (2 * 1) + -(y - a * x) ^ 2 / (2 * v)) := by
        rw [Real.exp_add]
        ring
    _ = _ := by rw [he, Real.exp_add]; ring

theorem freeOUReferenceKernel_symm {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    freeOUReferenceKernel t x y = freeOUReferenceKernel t y x := by
  simp only [freeOUReferenceKernel_eq_density]
  apply (div_eq_div_iff (heatKernel_pos zero_lt_one y).ne'
    (heatKernel_pos zero_lt_one x).ne').mpr
  simpa only [mul_comm] using ouDensity_detailedBalance ht x y

theorem integral_pointSourceStandardGaussian (f : ℝ → ℝ) :
    (∫ z, f z ∂pointSourceStandardGaussian) = ∫ z, heatKernel 1 z * f z := by
  rw [pointSourceStandardGaussian, integral_gaussianReal_eq_integral_smul (by norm_num)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [smul_eq_mul]
    have hz : heatKernel 1 (0 - z) = gaussianPDFReal 0 1 z :=
      heatKernel_sub_eq_gaussianPDFReal zero_lt_one 0 z
    rw [zero_sub, heatKernel_neg] at hz
    rw [hz]

/-- Kernel composition with the exact Gaussian reference measure. -/
theorem integral_freeOUReferenceKernel_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ z, freeOUReferenceKernel s x z * freeOUReferenceKernel t z y
      ∂pointSourceStandardGaussian) = freeOUReferenceKernel (s + t) x y := by
  rw [integral_pointSourceStandardGaussian]
  simp only [freeOUReferenceKernel_eq_density]
  calc
    _ = ∫ z, (ouDensity s x z * ouDensity t z y) / heatKernel 1 y := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        field_simp [(heatKernel_pos zero_lt_one z).ne', (heatKernel_pos zero_lt_one y).ne']
    _ = _ := by rw [integral_div, integral_ouDensity_mul hs ht]

/-- Integrability against the reference Gaussian is equivalent to
integrability after multiplication by its Lebesgue density. -/
theorem integrable_pointSourceStandardGaussian_iff (f : ℝ → ℝ) :
    Integrable f pointSourceStandardGaussian ↔ Integrable (fun z => heatKernel 1 z * f z) := by
  rw [pointSourceStandardGaussian, gaussianReal_of_var_ne_zero _ (by norm_num),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  exact ae_of_all _ fun z => by
    have hz : heatKernel 1 (0 - z) = gaussianPDFReal 0 1 z :=
      heatKernel_sub_eq_gaussianPDFReal zero_lt_one 0 z
    rw [zero_sub, heatKernel_neg] at hz
    simp [gaussianPDF, ← hz, heatKernel_nonneg, smul_eq_mul]

theorem integrable_freeOUReferenceKernel_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Integrable (fun z => freeOUReferenceKernel s x z * freeOUReferenceKernel t z y)
      pointSourceStandardGaussian := by
  let a := ouMean t
  let v := ouVariance s * a ^ 2
  have ha : 0 < a := ouMean_pos t
  have hv : 0 < v := mul_pos (ouVariance_pos hs) (sq_pos_of_pos ha)
  let g : ℝ → ℝ := fun w =>
    heatKernel (ouVariance t) (y - w) * heatKernel v (w - a * (ouMean s * x))
  have hg : Integrable g := integrable_heatKernel_mul_heatKernel (ouVariance_pos ht) hv _ _
  have hi := (hg.comp_mul_left' ha.ne').const_mul
    (a / heatKernel 1 y)
  refine (integrable_pointSourceStandardGaussian_iff _).mpr (hi.congr ?_)
  exact ae_of_all _ fun z => by
    dsimp only [g]
    simp only [freeOUReferenceKernel_eq_density, ouDensity]
    change a / heatKernel 1 y * (heatKernel (ouVariance t) (y - a * z) *
        heatKernel v (a * z - a * (ouMean s * x))) = _
    rw [heatKernel_sq_scale ha (ouVariance_pos hs),
      show a * (z - ouMean s * x) = a * z - a * (ouMean s * x) by ring]
    field_simp [(heatKernel_pos zero_lt_one z).ne', (heatKernel_pos zero_lt_one y).ne']
    rw [show a ^ 2 * ouVariance s = v by dsimp [v]; ring,
      show z * ouMean t = a * z by dsimp [a]; ring, mul_comm]

/-- The free OU kernel has the Hilbert–Schmidt square appearing in the
spectral proof, with no unnormalized Gaussian factors. -/
theorem integral_sq_freeOUReferenceKernel {t : ℝ} (ht : 0 < t) :
    (∫ x, (∫ y, freeOUReferenceKernel t x y ^ 2 ∂pointSourceStandardGaussian)
      ∂pointSourceStandardGaussian) = (1 - Real.exp (-t))⁻¹ := by
  have hh (x : ℝ) :
      (∫ y, freeOUReferenceKernel t x y ^ 2 ∂pointSourceStandardGaussian) =
      freeOUReferenceKernel (t + t) x x := by
    rw [← integral_freeOUReferenceKernel_mul ht ht x x]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [pow_two, freeOUReferenceKernel_symm ht y x]
  simp_rw [hh]
  rw [integral_pointSourceStandardGaussian]
  have hm : ouMean (t + t) = Real.exp (-t) := by unfold ouMean; congr 1; ring
  have hp : 0 < 1 - Real.exp (-t) := ouVariance_pos ht
  calc
    _ = ∫ x, heatKernel (ouVariance (t + t)) ((1 - Real.exp (-t)) * x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        dsimp only [freeOUReferenceKernel_eq_density, ouDensity]
        rw [hm, show x - Real.exp (-t) * x = (1 - Real.exp (-t)) * x by ring]
        field_simp [(heatKernel_pos zero_lt_one x).ne']
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp), smul_eq_mul]
      have hi := integral_heatKernel_sub (ouVariance_pos (add_pos ht ht)) (0 : ℝ)
      simp only [zero_sub, heatKernel_neg] at hi
      rw [hi, mul_one]

end SBM
