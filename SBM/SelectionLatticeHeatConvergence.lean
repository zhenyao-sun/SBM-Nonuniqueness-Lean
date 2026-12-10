import SBM.SelectionLatticeHeatEnergy
import SBM.HeatKernelEstimates
import SBM.RegularizedConvolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace SBM.SelectionLatticeHeatConvergence

open MeasureTheory Set Filter AddCircle
open scoped Topology

open SBM.SelectionLatticeHeatEnergy

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private def band : Set ℝ := Ioc (-(1 / 2)) (1 / 2)

private noncomputable def amplitude (h t ξ : ℝ) : ℝ :=
  band.indicator (fun u => Real.exp (-(t / h ^ 2) * (1 - Real.cos (2 * Real.pi * u)))) (h * ξ)

private noncomputable def phase (ξ z : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * ξ * z) : ℂ) * Complex.I)

private noncomputable def gaussian (t ξ : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi ^ 2 * t) * ξ ^ 2)

private theorem mesh_pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h :=
  self_mem_nhdsWithin

private theorem tendsto_mesh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  nhdsWithin_le_nhds

set_option maxHeartbeats 800000 in
private theorem tendsto_amplitude (t ξ : ℝ) :
    Tendsto (fun h => amplitude h t ξ) (𝓝[>] 0) (𝓝 (gaussian t ξ)) := by
  have hu : Tendsto (fun h : ℝ => h * ξ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_mesh.mul_const ξ
  have hband : ∀ᶠ h in 𝓝[>] 0, h * ξ ∈ band := by
    apply hu.eventually
    apply Filter.mem_of_superset (Ioo_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num))
    exact Ioo_subset_Ioc_self
  have hs : Tendsto (fun h : ℝ => Real.sinc (Real.pi * (h * ξ))) (𝓝[>] 0) (𝓝 1) := by
    have hv : Tendsto (fun h => Real.pi * (h * ξ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul Real.pi
    have h := Real.continuous_sinc.continuousAt (x := 0).tendsto.comp hv
    simpa only [mul_zero, Real.sinc_zero, Function.comp_def] using h
  have he : Tendsto
      (fun h : ℝ => Real.exp (-(2 * Real.pi ^ 2 * t) * ξ ^ 2 *
        Real.sinc (Real.pi * (h * ξ)) ^ 2)) (𝓝[>] 0) (𝓝 (gaussian t ξ)) := by
    have he' := (tendsto_const_nhds (x := -(2 * Real.pi ^ 2 * t) * ξ ^ 2)
      (f := 𝓝[>] (0 : ℝ))).mul (hs.pow 2)
    have hv := (Real.continuous_exp.continuousAt.tendsto.comp he')
    simpa only [Function.comp_def, one_pow, mul_one, gaussian] using hv
  apply he.congr'
  filter_upwards [mesh_pos, hband] with h hh hb
  rw [amplitude, indicator_of_mem hb]
  congr 1
  have hsin : Real.sin (Real.pi * (h * ξ)) =
      Real.pi * (h * ξ) * Real.sinc (Real.pi * (h * ξ)) := by
    set z := Real.pi * (h * ξ)
    by_cases hz : z = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz]
      field_simp
  rw [show 2 * Real.pi * (h * ξ) = 2 * (Real.pi * (h * ξ)) by ring,
    Real.cos_two_mul, show 1 - (2 * Real.cos (Real.pi * (h * ξ)) ^ 2 - 1) = 2 * Real.sin (Real.pi * (h * ξ)) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (h * ξ))], hsin]
  field_simp [hh.ne']

private theorem cosine_gap {u : ℝ} (hu : u ∈ band) :
    8 * u ^ 2 ≤ 1 - Real.cos (2 * Real.pi * u) := by
  have habs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu.1.le, hu.2⟩
  have hs := Real.le_sin_mul (x := 2 * |u|) (by positivity) (by linarith)
  rw [show Real.pi / 2 * (2 * |u|) = Real.pi * |u| by ring] at hs
  have hsq := mul_le_mul hs hs (by positivity : 0 ≤ 2 * |u|)
    ((by positivity : 0 ≤ 2 * |u|).trans hs)
  have hcos : Real.cos (2 * Real.pi * u) = Real.cos (2 * (Real.pi * |u|)) := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]; ring_nf
    · rw [abs_of_nonpos h, show 2 * (Real.pi * -u) = -(2 * Real.pi * u) by ring, Real.cos_neg]
  rw [hcos, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * |u|), sq_abs u]

private theorem amplitude_nonneg (h t ξ : ℝ) : 0 ≤ amplitude h t ξ := by
  classical
  by_cases hu : h * ξ ∈ band <;> simp [amplitude, hu, (Real.exp_pos _).le]

private theorem amplitude_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (ξ : ℝ) :
    amplitude h t ξ ≤ Real.exp (-(8 * t) * ξ ^ 2) := by
  by_cases hu : h * ξ ∈ band
  · rw [amplitude, indicator_of_mem hu, Real.exp_le_exp]
    calc
      _ ≤ -(t / h ^ 2) * (8 * (h * ξ) ^ 2) :=
        mul_le_mul_of_nonpos_left (cosine_gap hu) (neg_nonpos.mpr (by positivity))
      _ = _ := by field_simp [hh.ne']
  · rw [amplitude, indicator_of_notMem hu]
    positivity

private theorem measurable_amplitude (h t : ℝ) : Measurable (amplitude h t) :=
  ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).measurable.indicator
      measurableSet_Ioc).comp (measurable_const.mul measurable_id)

private theorem norm_phase (ξ z : ℝ) : ‖phase ξ z‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem measurable_phase (z : ℝ) : Measurable (fun ξ => phase ξ z) := by
  unfold phase
  fun_prop

private theorem rescale_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 < h) (f : AddCircle (1 : ℝ) → E) :
    (h⁻¹ : ℝ) • (∫ u, f u ∂haarAddCircle) =
      ∫ ξ : ℝ, band.indicator (fun u : ℝ => f (u : AddCircle (1 : ℝ))) (h * ξ) := by
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hh),
    integral_indicator (show MeasurableSet band from measurableSet_Ioc)]
  congr 1
  have hf := AddCircle.intervalIntegral_preimage 1 (-(1 / 2 : ℝ)) f
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    intervalIntegral.integral_of_le (by norm_num)] at hf
  exact hf.symm

private theorem re_fourier_one (u : ℝ) :
    ((fourier (T := 1) 1) (u : AddCircle (1 : ℝ))).re = Real.cos (2 * Real.pi * u) := by
  rw [fourier_coe_apply, Complex.exp_re]
  simp [Complex.mul_im]

private theorem row_density_eq_integral {h : ℝ} (hh : 0 < h) (t : ℝ) (n : ℤ) :
    row h t n / (h : ℂ) =
      ∫ ξ : ℝ, (amplitude h t ξ : ℂ) * phase ξ (h * n) := by
  rw [row, fourierCoeff, div_eq_mul_inv, mul_comm,
    ← Complex.ofReal_inv, ← Complex.real_smul]
  rw [rescale_circle hh]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hb : h * ξ ∈ band
  · rw [indicator_of_mem hb, amplitude, indicator_of_mem hb, smul_eq_mul, mul_comm]
    congr 1
    · rw [multiplier, re_fourier_one]
    · rw [phase, fourier_coe_apply]
      congr 1
      push_cast
      ring
  · rw [indicator_of_notMem hb, amplitude, indicator_of_notMem hb, Complex.ofReal_zero, zero_mul]

private theorem row_energy_eq_integral {h : ℝ} (hh : 0 < h) (t : ℝ) (x : ℝ) :
    (∫ y, realCellRow h t x y ^ 2) = ∫ ξ, amplitude h t ξ ^ 2 := by
  rw [(realCellRow_integral_sq hh t x).2, row_parseval, div_eq_inv_mul,
    ← smul_eq_mul, rescale_circle hh]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hb : h * ξ ∈ band
  · rw [indicator_of_mem hb, amplitude, indicator_of_mem hb, multiplier,
      re_fourier_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · rw [indicator_of_notMem hb, amplitude, indicator_of_notMem hb, zero_pow (by norm_num)]

private noncomputable def cellCenter (h z : ℝ) : ℝ :=
  h * (⌊z / h + 1 / 2⌋ : ℤ)

private theorem tendsto_cellCenter (z : ℝ) :
    Tendsto (fun h => cellCenter h z) (𝓝[>] 0) (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _ (by simpa using tendsto_mesh.div_const 2)
  filter_upwards [mesh_pos] with h hh
  rw [Real.dist_eq, abs_le]
  have hlo := Int.floor_le (z / h + 1 / 2)
  have hhi := Int.lt_floor_add_one (z / h + 1 / 2)
  have hz : h * (z / h + 1 / 2) = z + h / 2 := by field_simp [hh.ne']
  have hlo' := mul_le_mul_of_nonneg_left hlo hh.le
  have hhi' := mul_lt_mul_of_pos_left hhi hh
  rw [hz] at hlo' hhi'
  dsimp [cellCenter]
  constructor <;> nlinarith

private theorem gaussian_phase_integral {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (∫ ξ, (gaussian t ξ : ℂ) * phase ξ z) = (SBM.heatKernel t z : ℂ) := by
  let b := 2 * Real.pi ^ 2 * t
  have hb : 0 < b := by dsimp [b]; positivity
  have hg := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb)
    ((-2 * Real.pi * z : ℝ) : ℂ)
  have hin (ξ : ℝ) :
      (gaussian t ξ : ℂ) * phase ξ z =
        Complex.exp (Complex.I * ((-2 * Real.pi * z : ℝ) : ℂ) * ξ) *
          Complex.exp (-(b : ℂ) * (ξ : ℂ) ^ 2) := by
    rw [gaussian, phase, Complex.ofReal_exp, mul_comm]
    change Complex.exp _ * Complex.exp _ =
      Complex.exp _ * Complex.exp (-((2 * Real.pi ^ 2 * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2)
    congr 2 <;> push_cast <;> ring
  simp_rw [hin]
  rw [hg]
  have hpi : Real.pi / b = (2 * Real.pi * t)⁻¹ := by
    dsimp [b]
    field_simp [Real.pi_ne_zero, ht.ne']
  have hx : -( (-2 * Real.pi * z) ^ 2) / (4 * b) = -(z ^ 2) / (2 * t) := by
    dsimp [b]
    field_simp [Real.pi_ne_zero, ht.ne']
    ring
  have hpref : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℝ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le), ← Real.sqrt_eq_rpow,
      hpi, Real.sqrt_inv]
  have hexp : -(((-2 * Real.pi * z : ℝ) : ℂ) ^ 2) / (4 * (b : ℂ)) =
      ((-(z ^ 2) / (2 * t) : ℝ) : ℂ) := by
    exact_mod_cast hx
  rw [hpref, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, SBM.heatKernel, if_pos ht]

private theorem measurable_phase_integrand (h t z : ℝ) :
    Measurable (fun ξ => (amplitude h t ξ : ℂ) * phase ξ z) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_amplitude h t)).mul (measurable_phase z)

private theorem norm_phase_integrand (h t z ξ : ℝ) :
    ‖(amplitude h t ξ : ℂ) * phase ξ z‖ = amplitude h t ξ := by
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (amplitude_nonneg h t ξ)]

/-- At every positive lag, the cell row tends pointwise to the heat kernel with
diffusion coefficient one half. -/
theorem tendsto_realCellRow {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun h => realCellRow h t x y) (𝓝[>] 0) (𝓝 (SBM.heatKernel t (x - y))) := by
  let z := y - x
  have hlim : Tendsto (fun h => ∫ ξ, (amplitude h t ξ : ℂ) * phase ξ (cellCenter h z))
      (𝓝[>] 0) (𝓝 (∫ ξ, (gaussian t ξ : ℂ) * phase ξ z)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ξ => Real.exp (-(8 * t) * ξ ^ 2))
    · exact Filter.Eventually.of_forall fun h =>
        (measurable_phase_integrand h t (cellCenter h z)).aestronglyMeasurable
    · filter_upwards [mesh_pos] with h hh
      exact Filter.Eventually.of_forall fun ξ => by
        rw [norm_phase_integrand]
        exact amplitude_le hh ht ξ
    · exact integrable_exp_neg_mul_sq (by positivity)
    · filter_upwards with ξ
      have hp : Continuous (phase ξ) := by unfold phase; fun_prop
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_amplitude t ξ)).mul
        (hp.continuousAt.tendsto.comp (tendsto_cellCenter z))
  rw [gaussian_phase_integral ht] at hlim
  have heven : SBM.heatKernel t z = SBM.heatKernel t (x - y) := by
    rw [SBM.heatKernel, if_pos ht, SBM.heatKernel, if_pos ht]
    congr 2
    dsimp [z]
    ring
  rw [heven] at hlim
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hlim
  rw [Complex.ofReal_re] at hreal
  apply hreal.congr'
  filter_upwards [mesh_pos] with h hh
  exact congrArg Complex.re (row_density_eq_integral hh t ⌊z / h + 1 / 2⌋).symm

private theorem realCellRow_abs_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (x y : ℝ) :
    |realCellRow h t x y| ≤ ∫ ξ : ℝ, Real.exp (-(8 * t) * ξ ^ 2) := by
  let n : ℤ := ⌊(y - x) / h + 1 / 2⌋
  let f := fun ξ => (amplitude h t ξ : ℂ) * phase ξ (h * n)
  have hg : Integrable (fun ξ : ℝ => Real.exp (-(8 * t) * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hle (ξ : ℝ) : ‖f ξ‖ ≤ Real.exp (-(8 * t) * ξ ^ 2) := by
    dsimp [f]
    rw [norm_phase_integrand]
    exact amplitude_le hh ht ξ
  have hf : Integrable f :=
    hg.mono' (measurable_phase_integrand h t _).aestronglyMeasurable (Filter.Eventually.of_forall hle)
  change |(row h t n / (h : ℂ)).re| ≤ _
  rw [row_density_eq_integral hh t n]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_integral_le_integral_norm f).trans (integral_mono hf.norm hg hle))

private theorem tendsto_row_energy {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun h => ∫ y, realCellRow h t x y ^ 2)
      (𝓝[>] 0) (𝓝 (SBM.heatKernel (2 * t) 0)) := by
  have hlim : Tendsto (fun h => ∫ ξ, amplitude h t ξ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ ξ, gaussian t ξ ^ 2)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ => Real.exp (-(16 * t) * ξ ^ 2))
    · exact Filter.Eventually.of_forall fun h => ((measurable_amplitude h t).pow_const 2).aestronglyMeasurable
    · filter_upwards [mesh_pos] with h hh
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (sq_nonneg _), show Real.exp (-(16 * t) * ξ ^ 2) =
        Real.exp (-(8 * t) * ξ ^ 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
      exact pow_le_pow_left₀ (amplitude_nonneg h t ξ) (amplitude_le hh ht ξ) 2
    · exact integrable_exp_neg_mul_sq (by positivity)
    · exact Filter.Eventually.of_forall fun ξ => (tendsto_amplitude t ξ).pow 2
  have hg (ξ : ℝ) : gaussian t ξ ^ 2 = gaussian (2 * t) ξ := by
    rw [gaussian, pow_two, ← Real.exp_add, gaussian]
    congr 1
    ring
  have hgauss : (∫ ξ, gaussian (2 * t) ξ) = SBM.heatKernel (2 * t) 0 := by
    have H := gaussian_phase_integral (show 0 < 2 * t by positivity) 0
    simp only [phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, integral_complex_ofReal] at H
    exact_mod_cast H
  simp_rw [hg, hgauss] at hlim
  exact hlim.congr' (mesh_pos.mono fun h hh => (row_energy_eq_integral hh t x).symm)

private theorem heat_sq_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => SBM.heatKernel t (x - y) ^ 2) := by
  have hs (y : ℝ) : SBM.heatKernel t (y - x) = SBM.heatKernel t (x - y) := by
    rw [show y - x = -(x - y) by ring, SBM.heatKernel_neg]
  simpa only [hs, ← pow_two] using SBM.integrable_heatKernel_mul_heatKernel ht ht x x

private theorem measurable_heat_at_lag (x : ℝ) :
    Measurable (fun z : ℝ × ℝ => SBM.heatKernel z.1 (x - z.2)) := by
  unfold SBM.heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

private theorem row_cross_integrable {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => realCellRow h t x y * SBM.heatKernel t (x - y)) := by
  let C := ∫ ξ : ℝ, Real.exp (-(8 * t) * ξ ^ 2)
  have hm : Measurable (fun y : ℝ => (t, y)) := measurable_const.prodMk measurable_id
  apply ((SBM.integrable_heatKernel_sub ht x).const_mul C).mono'
    (((measurable_realCellRow hh x).comp hm).mul ((measurable_heat_at_lag x).comp hm)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    change ‖realCellRow h t x y * SBM.heatKernel t (x - y)‖ ≤ C * SBM.heatKernel t (x - y)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (SBM.heatKernel_nonneg t _)]
    exact mul_le_mul_of_nonneg_right (realCellRow_abs_le hh ht x y) (SBM.heatKernel_nonneg t _)

private theorem tendsto_row_cross {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun h => ∫ y, realCellRow h t x y * SBM.heatKernel t (x - y))
      (𝓝[>] 0) (𝓝 (SBM.heatKernel (2 * t) 0)) := by
  rw [← SBM.integral_sq_heatKernel_sub ht x]
  let C := ∫ ξ : ℝ, Real.exp (-(8 * t) * ξ ^ 2)
  apply tendsto_integral_filter_of_dominated_convergence (fun y => C * SBM.heatKernel t (x - y))
  · exact mesh_pos.mono fun h hh => (row_cross_integrable hh ht x).aestronglyMeasurable
  · filter_upwards [mesh_pos] with h hh
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (SBM.heatKernel_nonneg t _)]
    exact mul_le_mul_of_nonneg_right (realCellRow_abs_le hh ht x y) (SBM.heatKernel_nonneg t _)
  · exact (SBM.integrable_heatKernel_sub ht x).const_mul C
  · exact Filter.Eventually.of_forall fun y => by
      simpa only [pow_two] using (tendsto_realCellRow ht x y).mul_const (SBM.heatKernel t (x - y))

/-- The spatial squared error tends to zero on the whole real line at every positive lag. -/
theorem tendsto_realCellRow_spatial_error {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun h => ∫ y, (realCellRow h t x y - SBM.heatKernel t (x - y)) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim := ((tendsto_row_energy ht x).sub ((tendsto_row_cross ht x).const_mul 2)).add
    (tendsto_const_nhds (x := SBM.heatKernel (2 * t) 0))
  have hzero : SBM.heatKernel (2 * t) 0 - 2 * SBM.heatKernel (2 * t) 0 +
      SBM.heatKernel (2 * t) 0 = 0 := by ring
  rw [hzero] at hlim
  apply hlim.congr'
  filter_upwards [mesh_pos] with h hh
  have ha := (realCellRow_integral_sq hh t x).1
  have hb := (row_cross_integrable hh ht x).const_mul 2
  have hc := heat_sq_integrable ht x
  rw [← SBM.integral_sq_heatKernel_sub ht x, ← integral_const_mul]
  change ((∫ y, realCellRow h t x y ^ 2) -
    (∫ y, 2 * (realCellRow h t x y * SBM.heatKernel t (x - y)))) +
      (∫ y, SBM.heatKernel t (x - y) ^ 2) = _
  rw [← integral_sub ha hb]
  change (∫ y, ((fun y => realCellRow h t x y ^ 2) -
    (fun y => 2 * (realCellRow h t x y * SBM.heatKernel t (x - y)))) y) + _ = _
  rw [← integral_add (ha.sub hb) hc]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring

/-- Spatial squared error at one lag. -/
noncomputable def spatialError (h t x : ℝ) : ℝ :=
  ∫ y, (realCellRow h t x y - SBM.heatKernel t (x - y)) ^ 2

theorem spatialError_nonneg (h t x : ℝ) : 0 ≤ spatialError h t x :=
  integral_nonneg fun _ => sq_nonneg _

private theorem integrable_spatial_error {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => (realCellRow h t x y - SBM.heatKernel t (x - y)) ^ 2) := by
  convert ((realCellRow_integral_sq hh t x).1.sub ((row_cross_integrable hh ht x).const_mul 2)).add
    (heat_sq_integrable ht x) using 1
  ext y
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem measurable_spatial_error {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Measurable (fun t => spatialError h t x) := by
  have hm := ((measurable_realCellRow hh x).sub (measurable_heat_at_lag x)).pow_const 2
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem twice_heat_at_zero {t : ℝ} (ht : 0 < t) :
    SBM.heatKernel (2 * t) 0 = (Real.sqrt (4 * Real.pi))⁻¹ / Real.sqrt t := by
  rw [SBM.heatKernel, if_pos (by positivity), zero_pow (by norm_num), neg_zero, zero_div,
    Real.exp_zero, mul_one, show 2 * Real.pi * (2 * t) = (4 * Real.pi) * t by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), mul_inv, div_eq_mul_inv]

private theorem spatial_error_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (x : ℝ) :
    spatialError h t x ≤
      (2 * (Real.sqrt Real.pi / 4 + (Real.sqrt (4 * Real.pi))⁻¹)) * t ^ (-(1 / 2) : ℝ) := by
  have hi := (realCellRow_integral_sq hh t x).1.add (heat_sq_integrable ht x)
  calc
    _ ≤ ∫ y, 2 * (realCellRow h t x y ^ 2 + SBM.heatKernel t (x - y) ^ 2) :=
      integral_mono (integrable_spatial_error hh ht x) (hi.const_mul 2) fun y => by
        dsimp only
        nlinarith only [sq_nonneg (realCellRow h t x y + SBM.heatKernel t (x - y))]
    _ = 2 * ((∑' n : ℤ, ‖row h t n‖ ^ 2) / h + SBM.heatKernel (2 * t) 0) := by
      rw [integral_const_mul, integral_add (realCellRow_integral_sq hh t x).1 (heat_sq_integrable ht x),
        (realCellRow_integral_sq hh t x).2, SBM.integral_sq_heatKernel_sub ht x]
    _ ≤ 2 * (Real.sqrt Real.pi / (4 * Real.sqrt t) + SBM.heatKernel (2 * t) 0) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right (normalized_row_energy_le hh ht) _)
        (by norm_num)
    _ = _ := by
      rw [twice_heat_at_zero ht, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
      ring

/-- The spatial error is integrable in the lag on each finite horizon down to zero. -/
theorem integrableOn_spatialError {h T : ℝ} (hh : 0 < h) (hT : 0 ≤ T) (x : ℝ) :
    IntegrableOn (fun t => spatialError h t x) (Ioc 0 T) := by
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  let C := 2 * (Real.sqrt Real.pi / 4 + (Real.sqrt (4 * Real.pi))⁻¹)
  refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hp).const_mul C).mono'
    (measurable_spatial_error hh x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (spatialError_nonneg h t x)]
  exact spatial_error_le hh ht.1 x

/-- The time-integrated spatial squared error tends to zero on every finite lag window,
including the singular short-lag end. -/
theorem tendsto_realCellRow_integrated_error {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    Tendsto (fun h => ∫ t in Ioc 0 T, spatialError h t x) (𝓝[>] 0) (𝓝 0) := by
  let C := 2 * (Real.sqrt Real.pi / 4 + (Real.sqrt (4 * Real.pi))⁻¹)
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc 0 T)) (F := fun h t => spatialError h t x) (f := fun _ => 0)
    (fun t : ℝ => C * t ^ (-(1 / 2) : ℝ))
    (mesh_pos.mono fun h hh => (measurable_spatial_error hh x).aestronglyMeasurable)
    (by
      filter_upwards [mesh_pos] with h hh
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (spatialError_nonneg h t x)]
      exact spatial_error_le hh ht.1 x)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hp).const_mul C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact tendsto_realCellRow_spatial_error ht.1 x)
  simpa only [integral_zero] using hlim

/-- Translation covariance removes the center from each lag's squared spatial error. -/
theorem spatialError_eq_center_zero (h t x : ℝ) : spatialError h t x = spatialError h t 0 := by
  let f := fun y : ℝ => (realCellRow h t 0 y - SBM.heatKernel t (0 - y)) ^ 2
  have hf (y : ℝ) : (realCellRow h t x y - SBM.heatKernel t (x - y)) ^ 2 = f (y - x) := by
    simp [f, realCellRow, cellRow]
  simp_rw [spatialError, hf]
  -- Use translation invariance on the two displayed integrands.
  exact (integral_sub_right_eq_self (μ := volume) f x).trans
    (by rfl)

/-- The cell row in the time and space coordinates of the stochastic convolution. -/
noncomputable def latticeConvolutionKernel (h t x : ℝ) (z : SBM.SpaceTime) : ℝ :=
  if 0 < z.1 ∧ z.1 < t then realCellRow h (t - z.1) x z.2 else 0

private theorem measurable_lagCoords (t : ℝ) :
    Measurable (fun z : SBM.SpaceTime => (t - z.1, z.2)) :=
  (measurable_const.sub measurable_fst).prodMk measurable_snd

/-- Each causal lattice convolution row is measurable in the Walsh integration variables. -/
theorem measurable_latticeConvolutionKernel {h : ℝ} (hh : 0 < h) (t x : ℝ) :
    Measurable (latticeConvolutionKernel h t x) := by
  have hA : MeasurableSet (Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hm : Measurable (fun z : SBM.SpaceTime => realCellRow h (t - z.1) x z.2) := by
    have H := (measurable_realCellRow hh x).comp (measurable_lagCoords t)
    simpa only [Function.comp_apply] using H
  have heq : latticeConvolutionKernel h t x =
      (Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ)).indicator
        (fun z : SBM.SpaceTime => realCellRow h (t - z.1) x z.2) := by
    funext z
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · have hzA : z ∈ Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ) := ⟨hz, mem_univ _⟩
      rw [latticeConvolutionKernel, if_pos hz, indicator_of_mem hzA]
    · have hzA : z ∉ Ioo (0 : ℝ) t ×ˢ (univ : Set ℝ) := fun ha => hz ha.1
      rw [latticeConvolutionKernel, if_neg hz, indicator_of_notMem hzA]
  rw [heq]
  exact hm.indicator hA

set_option maxHeartbeats 300000 in
/-- The Walsh row error under positive-time Lebesgue intensity equals the
center-zero lag integral. -/
theorem latticeConvolutionKernel_error {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (x : ℝ) :
    Integrable (fun z => (latticeConvolutionKernel h t x z - SBM.convolutionKernel t x z) ^ 2)
      SBM.intensity ∧
      (∫ z, (latticeConvolutionKernel h t x z - SBM.convolutionKernel t x z) ^ 2 ∂SBM.intensity) =
        ∫ s in Ioc 0 t, spatialError h s 0 := by
  let A : Set SBM.SpaceTime := Ioo 0 t ×ˢ univ
  let f := fun z : SBM.SpaceTime =>
    (realCellRow h (t - z.1) x z.2 - SBM.heatKernel (t - z.1) (x - z.2)) ^ 2
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  have hμ : SBM.intensity.restrict A =
      (volume.restrict (Ioo 0 t)).prod (volume : Measure ℝ) := by
    rw [SBM.intensity, Measure.restrict_restrict_of_subset
      (show A ⊆ Ioi (0 : ℝ) ×ˢ univ from fun z hz => ⟨hz.1.1, mem_univ _⟩),
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have heq (z : SBM.SpaceTime) :
      (latticeConvolutionKernel h t x z - SBM.convolutionKernel t x z) ^ 2 =
        A.indicator f z := by
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · have hzA : z ∈ A := ⟨hz, mem_univ _⟩
      rw [latticeConvolutionKernel, if_pos hz, SBM.convolutionKernel, if_pos hz,
        indicator_of_mem hzA]
    · have hzA : z ∉ A := fun ha => hz ha.1
      rw [latticeConvolutionKernel, if_neg hz, SBM.convolutionKernel, if_neg hz,
        indicator_of_notMem hzA, sub_self, zero_pow (by norm_num)]
  have hm : Measurable f := by
    have H := (((measurable_realCellRow hh x).sub (measurable_heat_at_lag x)).pow_const 2).comp
      (measurable_lagCoords t)
    simpa only [f, Function.comp_apply] using H
  have H := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (integrableOn_spatialError hh ht x)
  have hlag : IntegrableOn (fun s => spatialError h (t - s) x) (Ioo 0 t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    simpa only [sub_zero, sub_self] using (H.comp_sub_left t).symm
  have hprod : Integrable f ((volume.restrict (Ioo 0 t)).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact integrable_spatial_error hh (sub_pos.mpr hs.2) x
    · have hf (z : SBM.SpaceTime) : ‖f z‖ = f z := Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [hf]
      exact hlag
  simp_rw [heq]
  rw [integrable_indicator_iff hA, integral_indicator hA]
  change Integrable f (SBM.intensity.restrict A) ∧ _
  rw [hμ]
  refine ⟨hprod, ?_⟩
  rw [integral_prod f hprod]
  change (∫ s in Ioo 0 t, spatialError h (t - s) x) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun s => spatialError h s x) t,
    sub_self, sub_zero, intervalIntegral.integral_of_le ht]
  simp_rw [spatialError_eq_center_zero h _ x]

/-- A single vanishing error constant works for all convolution rows in a fixed
time horizon, as required by the common-noise stability theorem. -/
theorem latticeConvolutionKernel_uniform_error {T : ℝ} (hT : 0 ≤ T) :
    ∃ ε : ℝ → ℝ, (∀ h, 0 ≤ ε h) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ h > 0, ∀ t ∈ Icc 0 T, ∀ x,
        Integrable (fun z => (latticeConvolutionKernel h t x z - SBM.convolutionKernel t x z) ^ 2)
          SBM.intensity ∧
          (∫ z, (latticeConvolutionKernel h t x z - SBM.convolutionKernel t x z) ^ 2 ∂SBM.intensity) ≤ ε h := by
  refine ⟨fun h => ∫ s in Ioc 0 T, spatialError h s 0, ?_,
    tendsto_realCellRow_integrated_error hT 0, ?_⟩
  · exact fun h => integral_nonneg (fun s => spatialError_nonneg h s 0)
  · intro h hh t ht x
    obtain ⟨hi, he⟩ := latticeConvolutionKernel_error hh ht.1 x
    refine ⟨hi, he.trans_le ?_⟩
    exact setIntegral_mono_set (integrableOn_spatialError hh hT 0)
      (Filter.Eventually.of_forall fun s => spatialError_nonneg h s 0)
      (Filter.Eventually.of_forall fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩)

end SBM.SelectionLatticeHeatConvergence
