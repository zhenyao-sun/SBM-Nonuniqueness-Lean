import SBM.InfinitePointSourceFiniteDifference
import Mathlib.MeasureTheory.Function.JacobianOneDim

open MeasureTheory Set
open scoped NNReal

namespace SBM

/-- Relative Gaussian coordinates for a physical heat profile at positive
time. Time is supplied in physical units in this definition. -/
noncomputable def logarithmicHeatProfile (w : ℝ × ℝ → ℝ) (s x : ℝ) : ℝ :=
  Real.sqrt s * w (s, Real.sqrt s * x) / heatKernel 1 x

/-- Free physical heat flow from a positive time is precisely the free
Ornstein–Uhlenbeck transition in relative Gaussian coordinates. -/
theorem heatFlow_logarithmic_conjugation (f : ℝ → ℝ) {a s : ℝ}
    (ha : 0 < a) (has : a < s) (x : ℝ) :
    Real.sqrt s * heatFlow f (s - a) (Real.sqrt s * x) / heatKernel 1 x =
      ∫ y, freeOUReferenceKernel (Real.log s - Real.log a) x y *
        (Real.sqrt a * f (Real.sqrt a * y) / heatKernel 1 y) ∂pointSourceStandardGaussian := by
  let r := Real.log s - Real.log a
  let A := Real.sqrt a
  let S := Real.sqrt s
  have hs := ha.trans has
  have hA : 0 < A := Real.sqrt_pos.mpr ha
  have hS : 0 < S := Real.sqrt_pos.mpr hs
  have hS₂ : S ^ 2 = s := Real.sq_sqrt hs.le
  have hA₂ : A ^ 2 = a := Real.sq_sqrt ha.le
  have hr : 0 < r := sub_pos.mpr (Real.log_lt_log ha has)
  have hex : Real.exp (-r) = a / s := by
    rw [show -r = Real.log a - Real.log s by dsimp [r]; ring, Real.exp_sub, Real.exp_log ha, Real.exp_log hs]
  have hm : ouMean r = A / S := by
    have hm₂ : ouMean r ^ 2 = Real.exp (-r) := by
      rw [ouMean, pow_two, ← Real.exp_add]
      congr 1
      ring
    have he : ouMean r ^ 2 = (A / S) ^ 2 := by rw [hm₂, hex, div_pow, hA₂, hS₂]
    have hp := ouMean_pos r
    have hq := div_nonneg hA.le hS.le
    nlinarith
  have hvar : ouVariance r = (s - a) / s := by rw [ouVariance, hex, sub_div, div_self hs.ne']
  have hd (y : ℝ) : ouDensity r y x = S * heatKernel (s - a) (S * x - A * y) := by
    rw [ouDensity, hm, hvar, heatKernel_sq_scale hS (div_pos (sub_pos.mpr has) hs), hS₂]
    rw [div_mul_cancel₀ _ hs.ne']
    congr 2
    field_simp
  rw [heatFlow, if_pos (sub_pos.mpr has), integral_pointSourceStandardGaussian]
  let g := fun z => heatKernel (s - a) (S * x - z) * f z
  change S * (∫ z, g z) / heatKernel 1 x =
    ∫ y, heatKernel 1 y * (freeOUReferenceKernel r x y * (A * f (A * y) / heatKernel 1 y))
  have he (y : ℝ) : heatKernel 1 y *
      (freeOUReferenceKernel r x y * (A * f (A * y) / heatKernel 1 y)) =
      (S / heatKernel 1 x) * (A * g (A * y)) := by
    rw [freeOUReferenceKernel_symm hr x y, freeOUReferenceKernel_eq_density, hd]
    dsimp [g]
    field_simp [(heatKernel_pos zero_lt_one x).ne', (heatKernel_pos zero_lt_one y).ne']
  simp_rw [he]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_mul_left g,
    abs_of_pos (inv_pos.mpr hA), smul_eq_mul, ← mul_assoc (A : ℝ), mul_inv_cancel₀ hA.ne', one_mul]
  ring

private theorem exp_image_Ioo_exact (l r : ℝ) :
    Real.exp '' Ioo l r = Ioo (Real.exp l) (Real.exp r) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Real.exp_lt_exp.mpr hy.1, Real.exp_lt_exp.mpr hy.2⟩
  · intro hx
    have hp : 0 < x := (Real.exp_pos _).trans hx.1
    refine ⟨Real.log x, ⟨?_, ?_⟩, Real.exp_log hp⟩
    · exact (Real.lt_log_iff_exp_lt hp).mpr hx.1
    · exact (Real.log_lt_iff_lt_exp hp).mpr hx.2

/-- The physical Duhamel term has the exact logarithmic-time source
Jacobian (e^r), in addition to the relative spatial normalization. -/
theorem heatDuhamel_logarithmic_conjugation (g : ℝ × ℝ → ℝ) {a s : ℝ}
    (ha : 0 < a) (has : a < s) (x : ℝ) :
    Real.sqrt s * heatDuhamel g a s (Real.sqrt s * x) / heatKernel 1 x =
      ∫ r in Ioo (Real.log a) (Real.log s), ∫ y,
        freeOUReferenceKernel (Real.log s - r) x y *
          (Real.exp r * logarithmicHeatProfile g (Real.exp r) y)
        ∂pointSourceStandardGaussian := by
  have hs := ha.trans has
  let h (v : ℝ) := heatFlow (fun y => g (v, y)) (s - v) (Real.sqrt s * x)
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := Ioo (Real.log a) (Real.log s)) measurableSet_Ioo
    (fun r _ => (Real.hasDerivAt_exp r).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _) h
  rw [exp_image_Ioo_exact, Real.exp_log ha, Real.exp_log hs] at hchange
  change Real.sqrt s * (∫ v in Ioo a s, h v) / heatKernel 1 x = _
  rw [hchange, mul_div_assoc, div_eq_inv_mul, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hrs : Real.exp r < s := by
    have hlt := Real.exp_lt_exp.mpr hr.2
    rwa [Real.exp_log hs] at hlt
  have he := heatFlow_logarithmic_conjugation (fun y => g (Real.exp r, y)) (Real.exp_pos r) hrs x
  change Real.sqrt s * h (Real.exp r) / heatKernel 1 x = _ at he
  rw [Real.log_exp] at he
  change (Real.sqrt s * (heatKernel 1 x)⁻¹) * (Real.exp r * h (Real.exp r)) = _
  rw [show (Real.sqrt s * (heatKernel 1 x)⁻¹) * (Real.exp r * h (Real.exp r)) =
      Real.exp r * (Real.sqrt s * h (Real.exp r) / heatKernel 1 x) by ring,
    he, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only [logarithmicHeatProfile]; ring

/-- In logarithmic time the finite/infinite difference is a mild
Ornstein–Uhlenbeck solution with the scaled average killing rate. -/
theorem pointSource_difference_logarithmic_mild {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    {q : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    {l r : ℝ} (hlr : l < r) (x : ℝ) :
    let U := infinitePointSource F
    let W := fun p => U p - v p
    let h (t y : ℝ) := logarithmicHeatProfile W (Real.exp t) y
    let A (t y : ℝ) := Real.exp t * ((U (Real.exp t, Real.sqrt (Real.exp t) * y) +
      v (Real.exp t, Real.sqrt (Real.exp t) * y)) / 2)
    h r x = (∫ y, freeOUReferenceKernel (r - l) x y * h l y ∂pointSourceStandardGaussian) -
      ∫ t in Ioo l r, ∫ y, freeOUReferenceKernel (r - t) x y * (A t y * h t y)
        ∂pointSourceStandardGaussian := by
  let U := infinitePointSource F
  let W := fun p => U p - v p
  let g := fun p => ((U p + v p) / 2) * W p
  have ha := Real.exp_pos l
  have has := Real.exp_lt_exp.mpr hlr
  have hW := pointSource_difference_linear_mild hF hFB hconv hq hv ha has (Real.sqrt (Real.exp r) * x)
  change W (Real.exp r, Real.sqrt (Real.exp r) * x) =
    heatFlow (fun y => W (Real.exp l, y)) (Real.exp r - Real.exp l) (Real.sqrt (Real.exp r) * x) -
      heatDuhamel g (Real.exp l) (Real.exp r) (Real.sqrt (Real.exp r) * x) at hW
  change Real.sqrt (Real.exp r) * W (Real.exp r, Real.sqrt (Real.exp r) * x) / heatKernel 1 x = _
  rw [hW, mul_sub, sub_div, heatFlow_logarithmic_conjugation _ ha has,
    heatDuhamel_logarithmic_conjugation g ha has, Real.log_exp, Real.log_exp]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only [logarithmicHeatProfile, g, W, U]; ring

end SBM
