import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure X} [IsFiniteMeasure ν]

theorem fourth_add_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h : 0 ≤ (x - y) ^ 2 * ((x - y) ^ 2 + 6 * (x + y) ^ 2) := by positivity
  nlinarith

omit [IsProbabilityMeasure P] in
/-- Fourth-moment bounds combine under addition. -/
theorem fourthMoment_add {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hF : Integrable (fun ω => f ω ^ 4) P ∧ (∫ ω, f ω ^ 4 ∂P) ≤ C)
    (hG : Integrable (fun ω => g ω ^ 4) P ∧ (∫ ω, g ω ^ 4 ∂P) ≤ D) :
    Integrable (fun ω => (f ω + g ω) ^ 4) P ∧
      (∫ ω, (f ω + g ω) ^ 4 ∂P) ≤ 8 * (C + D) := by
  have hDom : Integrable (fun ω => 8 * (f ω ^ 4 + g ω ^ 4)) P :=
    (hF.1.add hG.1).const_mul 8
  have hUpper (ω : Ω) := fourth_add_le (f ω) (g ω)
  have hI := hDom.mono' ((hf.add hg).pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (f ω + g ω) ^ 4)]
      exact hUpper ω)
  refine ⟨hI, (integral_mono_ae hI hDom (ae_of_all _ hUpper)).trans ?_⟩
  rw [integral_const_mul, integral_add hF.1 hG.1]
  exact mul_le_mul_of_nonneg_left (add_le_add hF.2 hG.2) (by norm_num)

theorem secondMoment_of_fourthMoment {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (h : Integrable (fun ω => f ω ^ 4) P ∧ (∫ ω, f ω ^ 4 ∂P) ≤ C) :
    Integrable (fun ω => f ω ^ 2) P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ 1 + C := by
  have hUpper (ω : Ω) : f ω ^ 2 ≤ 1 + f ω ^ 4 := by
    nlinarith [sq_nonneg (f ω ^ 2 - 1 / 2)]
  have hDom : Integrable (fun ω => 1 + f ω ^ 4) P := (integrable_const (1 : ℝ)).add h.1
  have hI := hDom.mono' (hf.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hUpper ω)
  refine ⟨hI, (integral_mono_ae hI hDom (ae_of_all _ hUpper)).trans ?_⟩
  rw [integral_add (integrable_const _) h.1]
  simpa using add_le_add_left h.2 1

omit [IsProbabilityMeasure P] in
/-- A difference has a bounded second moment whenever both terms do. -/
theorem secondMoment_sub {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hF : Integrable (fun ω => f ω ^ 2) P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ B)
    (hG : Integrable (fun ω => g ω ^ 2) P ∧ (∫ ω, g ω ^ 2 ∂P) ≤ C) :
    Integrable (fun ω => (f ω - g ω) ^ 2) P ∧
      (∫ ω, (f ω - g ω) ^ 2 ∂P) ≤ 2 * (B + C) := by
  have hDom := (hF.1.add hG.1).const_mul (2 : ℝ)
  have hLe (ω : Ω) : (f ω - g ω) ^ 2 ≤ 2 * (f ω ^ 2 + g ω ^ 2) := by
    nlinarith [sq_nonneg (f ω + g ω)]
  have hI := hDom.mono' ((hf.sub hg).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hLe ω)
  refine ⟨hI, (integral_mono hI hDom hLe).trans ?_⟩
  rw [integral_const_mul]
  change 2 * (∫ ω, f ω ^ 2 + g ω ^ 2 ∂P) ≤ 2 * (B + C)
  rw [integral_add hF.1 hG.1]
  linarith [hF.2, hG.2]

/-- The fourth moment is bounded by the fourth power of a bound on
any pointwise Lᵖ norm of order at least four. -/
theorem fourthMoment_of_eLpNorm_bound {f : Ω → ℝ} {p : ℝ≥0∞} (hp : 4 ≤ p)
    (hf : MemLp f p P) {C : ℝ} (hC : 0 ≤ C) (hBound : eLpNorm f p P ≤ ENNReal.ofReal C) :
    Integrable (fun ω => f ω ^ 4) P ∧ (∫ ω, f ω ^ 4 ∂P) ≤ C ^ 4 := by
  have h₄ : MemLp f 4 P := hf.mono_exponent hp
  have hn : eLpNorm f 4 P ≤ ENNReal.ofReal C :=
    (eLpNorm_le_eLpNorm_of_exponent_le hp hf.1).trans hBound
  have hI : Integrable (fun ω => f ω ^ 4) P := by
    refine (h₄.integrable_norm_pow (p := 4) (by decide)).congr (ae_of_all _ fun ω => ?_)
    change ‖f ω‖ ^ (4 : ℕ) = f ω ^ (4 : ℕ)
    rw [Real.norm_eq_abs, pow_abs, abs_of_nonneg (by positivity)]
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rw [ENNReal.toReal_ofReal hC, h₄.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hReal
  have hFour : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hE : (∫ ω, ‖f ω‖ ^ ((4 : ℝ≥0∞).toReal) ∂P) = ∫ ω, f ω ^ 4 ∂P := by
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      change ‖f ω‖ ^ ((4 : ℝ≥0∞).toReal) = f ω ^ (4 : ℕ)
      rw [hFour, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.norm_eq_abs, pow_abs, abs_of_nonneg (by positivity)]
  have hPos : 0 ≤ ∫ ω, f ω ^ 4 ∂P := integral_nonneg fun _ => by positivity
  rw [hE, hFour, ENNReal.toReal_ofReal (Real.rpow_nonneg hPos _)] at hReal
  have hPow := pow_le_pow_left₀ (Real.rpow_nonneg hPos (4 : ℝ)⁻¹) hReal 4
  rw [← Real.rpow_mul_natCast hPos] at hPow
  norm_num at hPow
  exact ⟨hI, hPow⟩

private theorem integral_pow_four_le_of_finite {v : X → ℝ}
    (hv : Integrable v ν) (hv4 : Integrable (fun x => v x ^ 4) ν) :
    (∫ x, v x ∂ν) ^ 4 ≤ (ν.real univ) ^ 3 * ∫ x, v x ^ 4 ∂ν := by
  by_cases hν : ν = 0
  · simp [hν]
  haveI : NeZero ν := ⟨hν⟩
  have hνpos : 0 < ν.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hν) (measure_ne_top ν univ)
  have hConv : ConvexOn ℝ univ (fun x : ℝ => x ^ 4) :=
    (show Even (4 : ℕ) by decide).convexOn_pow
  have h := hConv.map_average_le (continuousOn_pow 4) isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hv hv4
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, mul_pow, inv_pow] at h
  calc
    (∫ x, v x ∂ν) ^ 4 = (ν.real univ) ^ 4 *
        (((ν.real univ) ^ 4)⁻¹ * (∫ x, v x ∂ν) ^ 4) := by field_simp [hνpos.ne']
    _ ≤ (ν.real univ) ^ 4 * ((ν.real univ)⁻¹ * ∫ x, v x ^ 4 ∂ν) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (ν.real univ) ^ 3 * ∫ x, v x ^ 4 ∂ν := by field_simp [hνpos.ne']

/-- Uniform fourth moments of spatial observations control the fourth
moment of their integral over any finite test measure. -/
theorem testedIntegral_fourthMoment
    (f : Ω × X → ℝ) (hf : Measurable f) {M : ℝ}
    (h : ∀ x, Integrable (fun ω => f (ω, x) ^ 4) P ∧
      (∫ ω, f (ω, x) ^ 4 ∂P) ≤ M) :
    Integrable (fun ω => (∫ x, f (ω, x) ∂ν) ^ 4) P ∧
      (∫ ω, (∫ x, f (ω, x) ∂ν) ^ 4 ∂P) ≤ (ν.real univ) ^ 4 * M := by
  let g (z : Ω × X) := f z ^ 4
  have hg : Measurable g := hf.pow_const 4
  have hg₀ (z) : 0 ≤ g z := by dsimp [g]; positivity
  have hgSec : Measurable (fun x => ∫ ω, g (ω, x) ∂P) :=
    (hg.stronglyMeasurable.integral_prod_left' (μ := P)).measurable
  have hgProd : Integrable g (P.prod ν) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun x => (h x).1, ?_⟩
    have hb : Integrable (fun x => ∫ ω, g (ω, x) ∂P) ν :=
      Integrable.of_bound hgSec.aestronglyMeasurable M (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (integral_nonneg fun ω => hg₀ (ω, x))]
        exact (h x).2)
    simpa only [Real.norm_of_nonneg (hg₀ _)] using hb
  have hfProd : Integrable f (P.prod ν) := by
    apply ((integrable_const (1 : ℝ)).add hgProd).mono' hf.aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs]
    change |f z| ≤ 1 + f z ^ 4
    by_cases hz : |f z| ≤ 1
    · exact hz.trans (le_add_of_nonneg_right (by positivity))
    · have hpow : |f z| ^ 1 ≤ |f z| ^ 4 := pow_le_pow_right₀ (le_of_not_ge hz) (by decide)
      rw [pow_one, pow_abs, abs_of_nonneg (by positivity : 0 ≤ f z ^ 4)] at hpow
      linarith
  let C := (ν.real univ) ^ 3
  have hDom : ∀ᵐ ω ∂P, (∫ x, f (ω, x) ∂ν) ^ 4 ≤ C * ∫ x, g (ω, x) ∂ν := by
    filter_upwards [hfProd.prod_right_ae, hgProd.prod_right_ae] with ω hω hgω
    exact integral_pow_four_le_of_finite hω hgω
  have hMeas : Measurable (fun ω => (∫ x, f (ω, x) ∂ν) ^ 4) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.pow_const 4
  have hDomI := hgProd.integral_prod_left.const_mul C
  have hI := hDomI.mono' hMeas.aestronglyMeasurable
    (hDom.mono fun ω hω => by simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (∫ x, f (ω, x) ∂ν) ^ 4)] using hω)
  refine ⟨hI, ?_⟩
  calc
    (∫ ω, (∫ x, f (ω, x) ∂ν) ^ 4 ∂P) ≤ ∫ ω, C * ∫ x, g (ω, x) ∂ν ∂P :=
      integral_mono_ae hI hDomI hDom
    _ = C * ∫ x, ∫ ω, g (ω, x) ∂P ∂ν := by
      rw [integral_const_mul, ← integral_prod _ hgProd, integral_prod_symm _ hgProd]
    _ ≤ C * (ν.real univ * M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← smul_eq_mul, ← integral_const]
      exact integral_mono_ae hgProd.integral_prod_right (integrable_const _) (ae_of_all _ fun x => (h x).2)
    _ = (ν.real univ) ^ 4 * M := by dsimp [C]; ring

end SBM
