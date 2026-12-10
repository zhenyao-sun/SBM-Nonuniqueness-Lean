import SBM.SelectionLimit
import SBM.SelectionLaplaceMoments
import SBM.HeatKernelEstimates
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ProbabilityTheory

open SBM.SelectionLaplaceMoments

namespace SBM.SelectionTwoTimeLaplace

/-- Differentiate the exact conditional Laplace formula at one
positive strength. The difference quotients on the transform side
inherit the conditional first-moment bound from the random variable. -/
theorem conditional_laplace_moment {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX : @Measurable Ω ℝ m₀ _ X) (hXi : Integrable X μ) (hX₀ : 0 ≤ᵐ[μ] X)
    {q : ℝ} (hq : 0 ≤ q) {V : ℝ → Ω → ℝ} {D : Ω → ℝ}
    (hV : ∀ s ≥ q, @Measurable Ω ℝ m _ (V s)) (hD : @Measurable Ω ℝ m _ D)
    (hLap : ∀ s ≥ q, μ[(fun p => Real.exp (-(s * X p))) | m] =ᵐ[μ]
      fun p => Real.exp (-V s p))
    (hDeriv : ∀ᵐ p ∂μ, HasDerivWithinAt (fun s => V s p) (D p) (Ici q) q) :
    μ[(fun p => X p * Real.exp (-(q * X p))) | m] =ᵐ[μ]
      fun p => Real.exp (-V q p) * D p := by
  letI : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let s (n : ℕ) := q + h n
  have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hs (n : ℕ) : q ≤ s n := le_add_of_nonneg_right (hh n).le
  have hlim : Tendsto s atTop (𝓝[Ioi q] q) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hqseq : Tendsto (fun n : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
      simpa [s, h] using hqseq.add tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun n => lt_add_of_pos_right q (hh n)
  let F (r : ℝ) (p : Ω) := Real.exp (-(r * X p))
  let G (r : ℝ) (p : Ω) := Real.exp (-V r p)
  let f (n : ℕ) (p : Ω) := (h n)⁻¹ * (F q p - F (s n) p)
  let g (n : ℕ) (p : Ω) := (h n)⁻¹ * (G q p - G (s n) p)
  let L (p : Ω) := X p * F q p
  let Lg (p : Ω) := G q p * D p
  have hFi (r : ℝ) (hr : 0 ≤ r) : Integrable (F r) μ := by
    simpa only [F, one_mul] using @integrable_mul_laplace Ω m₀ μ (fun _ => (1 : ℝ)) X
      (integrable_const _) hX hX₀ r hr
  have hGm (r : ℝ) (hr : q ≤ r) : StronglyMeasurable[m] (G r) :=
    (Real.continuous_exp.measurable.comp (hV r hr).neg).stronglyMeasurable
  have hGi (r : ℝ) (hr : q ≤ r) : Integrable (G r) μ :=
    integrable_condExp.congr (hLap r hr)
  have hfi (n : ℕ) : Integrable (f n) μ :=
    ((hFi q hq).sub (hFi (s n) (hq.trans (hs n)))).const_mul _
  have hgi (n : ℕ) : Integrable (g n) μ :=
    ((hGi q le_rfl).sub (hGi (s n) (hs n))).const_mul _
  have hgm (n : ℕ) : StronglyMeasurable[m] (g n) :=
    ((hGm q le_rfl).sub (hGm (s n) (hs n))).const_mul _
  have hfG (n : ℕ) : μ[f n | m] =ᵐ[μ] g n := by
    have hsub := condExp_sub (hFi q hq) (hFi (s n) (hq.trans (hs n))) m
    have hs' := condExp_smul (μ := μ) ((h n)⁻¹) (F q - F (s n)) m
    filter_upwards [hsub, hs', hLap q le_rfl, hLap (s n) (hs n)] with p hp hs hq' hr
    change (μ[((h n)⁻¹ • (F q - F (s n))) | m]) p = _
    rw [hs]
    change (h n)⁻¹ * (μ[F q - F (s n) | m]) p = _
    rw [hp]
    change (h n)⁻¹ * ((μ[F q | m]) p - (μ[F (s n) | m]) p) = _
    rw [hq', hr]
  have hfb (n : ℕ) : ∀ᵐ p ∂μ, 0 ≤ f n p ∧ f n p ≤ X p := by
    filter_upwards [hX₀] with p hp
    have he : 0 ≤ 1 - Real.exp (-(h n * X p)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hh n).le hp)))
    have hc : 1 - Real.exp (-(h n * X p)) ≤ h n * X p := by
      linarith only [Real.add_one_le_exp (-(h n * X p))]
    have hfac : f n p = F q p * ((1 - Real.exp (-(h n * X p))) / h n) := by
      dsimp [f, F, s]
      rw [show -((q + h n) * X p) = -(q * X p) + -(h n * X p) by ring, Real.exp_add]
      ring
    rw [hfac]
    refine ⟨mul_nonneg (Real.exp_pos _).le (div_nonneg he (hh n).le), ?_⟩
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (hh n)).2 (by simpa only [mul_comm] using hc))
      (Real.exp_pos _).le).trans (mul_le_of_le_one_left hp
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq hp))))
  have hgb (n : ℕ) : ∀ᵐ p ∂μ, 0 ≤ g n p ∧ g n p ≤ (μ[X | m]) p := by
    have hl : (μ[(fun _ => (0 : ℝ)) | m]) ≤ᵐ[μ] μ[f n | m] :=
      condExp_mono (integrable_const _) (hfi n) ((hfb n).mono fun _ h => h.1)
    have hu : μ[f n | m] ≤ᵐ[μ] μ[X | m] :=
      condExp_mono (hfi n) hXi ((hfb n).mono fun _ h => h.2)
    rw [condExp_const hm] at hl
    filter_upwards [hl, hu, hfG n] with p hp hu he
    exact ⟨he ▸ hp, he ▸ hu⟩
  have hseq (U : ℝ → ℝ) {d : ℝ} (hd : HasDerivWithinAt U d (Ici q) q) :
      Tendsto (fun n => (h n)⁻¹ * (U q - U (s n))) atTop (𝓝 (-d)) := by
    have hds : Tendsto (slope U q) (𝓝[>] q) (𝓝 d) := by
      apply (hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp
      exact hd.mono Ioi_subset_Ici_self
    refine (hds.comp hlim).neg.congr' (Eventually.of_forall fun n => ?_)
    change -slope U q (s n) = _
    rw [slope_def_field, show s n - q = h n by dsimp [s]; ring]
    ring
  have hfLim : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 (L p)) :=
    ae_of_all _ fun p => by
      have hder : HasDerivAt (fun r => F r p) (-(L p)) q := by
        have h' := ((hasDerivAt_id q).mul_const (X p)).neg.exp
        convert h' using 1
        simp only [L, F, id_eq, Pi.neg_apply]
        ring
      simpa only [neg_neg] using hseq (fun r => F r p) hder.hasDerivWithinAt
  have hgLim : ∀ᵐ p ∂μ, Tendsto (fun n => g n p) atTop (𝓝 (Lg p)) :=
    hDeriv.mono fun p hp => by
      have hder : HasDerivWithinAt (fun r => G r p) (-(Lg p)) (Ici q) q := by
        convert hp.neg.exp using 1
        simp only [Lg, G, Pi.neg_apply]
        ring
      simpa only [neg_neg] using hseq (fun r => G r p) hder
  have hgLimBound : ∀ᵐ p ∂μ, 0 ≤ Lg p ∧ Lg p ≤ (μ[X | m]) p := by
    filter_upwards [hgLim, ae_all_iff.2 hgb] with p hp hb
    exact ⟨ge_of_tendsto hp (Eventually.of_forall fun n => (hb n).1),
      le_of_tendsto hp (Eventually.of_forall fun n => (hb n).2)⟩
  have hLgm : StronglyMeasurable[m] Lg := (hGm q le_rfl).mul hD.stronglyMeasurable
  have hLgi : Integrable Lg μ :=
    integrable_condExp.mono' (hLgm.mono hm).aestronglyMeasurable (hgLimBound.mono fun p hp =>
      (Real.norm_of_nonneg hp.1).trans_le hp.2)
  have hgSelf : μ[Lg | m] = Lg := condExp_of_stronglyMeasurable hm hLgm hLgi
  have hcond := tendsto_condExp_unique (m := m) f g L Lg hfi hgi hfLim hgLim X hXi
    (μ[X | m]) integrable_condExp
    (fun n => (hfb n).mono fun p hp => (Real.norm_of_nonneg hp.1).trans_le hp.2)
    (fun n => (hgb n).mono fun p hp => (Real.norm_of_nonneg hp.1).trans_le hp.2)
    (fun n => (hfG n).trans (Eventually.of_forall fun p => by
      rw [condExp_of_stronglyMeasurable hm (hgm n) (hgi n)]))
  rw [hgSelf] at hcond
  exact hcond

/-- The normalized Gaussian profile of the strength derivative.
The minimum from the physical kernel estimate cancels the strength
factor at every strictly positive lag, including lags below q⁻². -/
theorem scaled_strength_le_heatKernel {q u ell C c z : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hC : 0 ≤ C) (hc : 0 < c) :
    q ^ (2 * ell) *
      (C * u ^ (-(1 / 2 : ℝ)) * min 1 ((q ^ 2 * u) ^ (-ell)) *
        Real.exp (-(c * z ^ 2 / u))) ≤
      (C * Real.sqrt (Real.pi / c)) * u ^ (-ell) * SBM.heatKernel (u / (2 * c)) z := by
  have hqu : 0 < q ^ 2 * u := by positivity
  have hcancel : q ^ (2 * ell) * (q ^ 2 * u) ^ (-ell) = u ^ (-ell) := by
    rw [Real.mul_rpow (sq_nonneg q) hu.le, ← Real.rpow_natCast_mul hq.le]
    norm_num
    rw [Real.rpow_neg hq.le, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne', one_mul]
  have hQ : 0 ≤ q ^ (2 * ell) := Real.rpow_nonneg hq.le _
  have hp : 0 ≤ C * u ^ (-(1 / 2 : ℝ)) := by positivity
  have hs : 0 < u / (2 * c) := by positivity
  have hσ : Real.sqrt (Real.pi / c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hshape : Real.sqrt (Real.pi / c) * SBM.heatKernel (u / (2 * c)) z =
      u ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * z ^ 2 / u)) := by
    rw [SBM.heatKernel, if_pos hs,
      show 2 * Real.pi * (u / (2 * c)) = (Real.pi / c) * u by ring,
      Real.sqrt_mul (by positivity : 0 ≤ Real.pi / c),
      show -(z ^ 2) / (2 * (u / (2 * c))) = -(c * z ^ 2 / u) by
        field_simp [hc.ne', hu.ne'],
      Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow, mul_inv_rev]
    field_simp [hσ]
  calc
    _ ≤ q ^ (2 * ell) *
        (C * u ^ (-(1 / 2 : ℝ)) * ((q ^ 2 * u) ^ (-ell)) *
          Real.exp (-(c * z ^ 2 / u))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hp) (Real.exp_pos _).le) hQ
    _ = C * (q ^ (2 * ell) * (q ^ 2 * u) ^ (-ell)) *
        (u ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * z ^ 2 / u))) := by ring
    _ = _ := by rw [hcancel, ← hshape]; ring

/-- The first absolute displacement of the Gaussian is at most
its standard deviation. This uses its existing variance formula. -/
theorem gaussian_displacement {y v : ℝ} (hv : 0 < v) :
    Integrable (fun z => |z - y|) (gaussianReal y ⟨v, hv.le⟩) ∧
      (∫ z, |z - y| ∂gaussianReal y ⟨v, hv.le⟩) ≤ Real.sqrt v := by
  let ν := gaussianReal y ⟨v, hv.le⟩
  have hLp : MemLp (fun z : ℝ => z - y) 2 ν :=
    (memLp_id_gaussianReal (μ := y) (v := ⟨v, hv.le⟩) 2).sub (memLp_const y)
  have hAbs : MemLp (fun z : ℝ => |z - y|) 2 ν := by
    simpa only [Real.norm_eq_abs] using hLp.norm
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const _
  have hv2 : (∫ z, (z - y) ^ 2 ∂ν) = v := by
    have h := variance_fun_id_gaussianReal (μ := y) (v := ⟨v, hv.le⟩)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable, integral_id_gaussianReal] at h
    exact h
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (ae_of_all ν fun z => abs_nonneg (z - y)) (ae_of_all ν fun _ => zero_le_one)
    (by simpa using hAbs) (by simpa using hOne)
  simp only [mul_one, ← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs, hv2,
    one_pow, integral_const, measureReal_univ_eq_one, one_smul, Real.sqrt_one, mul_one] at hCS
  exact ⟨hAbs.integrable one_le_two, hCS⟩

/-- Gaussian smoothing of the spatial mixed bound adds exactly one
standard-deviation scale to the two offsets. -/
theorem heatKernel_linear_offset {a x y v : ℝ} (hv : 0 < v) (ha : 0 ≤ a) :
    Integrable (fun z => SBM.heatKernel v (y - z) * (a + |z - x|)) ∧
      (∫ z, SBM.heatKernel v (y - z) * (a + |z - x|)) ≤ a + |x - y| + Real.sqrt v := by
  let ν := gaussianReal y ⟨v, hv.le⟩
  obtain ⟨hi, hb⟩ := gaussian_displacement (y := y) hv
  have htri (z : ℝ) : |z - x| ≤ |z - y| + |x - y| := by
    simpa only [sub_add_sub_cancel, abs_sub_comm y x] using abs_add_le (z - y) (y - x)
  have hcont : Measurable (fun z : ℝ => a + |z - x|) := by fun_prop
  have hGi : Integrable (fun z : ℝ => a + |z - x|) ν := by
    refine ((integrable_const (a + |x - y|)).add hi).mono' hcont.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (add_nonneg ha (abs_nonneg _))]
      have h := htri z
      change _ ≤ (a + |x - y|) + |z - y|
      linarith
  have hGbd : (∫ z, a + |z - x| ∂ν) ≤ a + |x - y| + Real.sqrt v := by
    have h := integral_mono hGi ((integrable_const (a + |x - y|)).add hi) (fun z => by
      change _ ≤ (a + |x - y|) + |z - y|
      linarith [htri z])
    rw [integral_add' (integrable_const _) hi, integral_const, measureReal_univ_eq_one, one_smul] at h
    linarith only [h, hb]
  have hv' : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact hv.ne' (congrArg NNReal.toReal h)
  have hp (z : ℝ) : SBM.heatKernel v (y - z) = gaussianPDFReal y ⟨v, hv.le⟩ z :=
    SBM.heatKernel_sub_eq_gaussianPDFReal hv _ _
  refine ⟨?_, ?_⟩
  · rw [show ν = volume.withDensity (gaussianPDF y ⟨v, hv.le⟩) from
      gaussianReal_of_var_ne_zero _ hv'] at hGi
    have hPdf := (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF y ⟨v, hv.le⟩) (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hGi
    simpa only [hp, toReal_gaussianPDF, smul_eq_mul] using hPdf
  · rw [integral_gaussianReal_eq_integral_smul hv'] at hGbd
    simpa only [hp, smul_eq_mul] using hGbd

/-- Fubini and the deterministic Gaussian offset bound carry the earlier
mixed first moment through the upper heat kernel. -/
theorem integral_weighted_heat_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {L : Ω → ℝ} {U : Ω → ℝ → ℝ} {v a C x y : ℝ}
    (hv : 0 < v) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hL : Measurable L) (hU : Measurable (fun p : Ω × ℝ => U p.1 p.2))
    (hL₀ : ∀ p, 0 ≤ L p) (hU₀ : ∀ p z, 0 ≤ U p z)
    (hI : ∀ z, Integrable (fun p => L p * U p z) μ)
    (hM : ∀ z, (∫ p, L p * U p z ∂μ) ≤ C * (a + |z - x|)) :
    Integrable (fun p => L p * ∫ z, SBM.heatKernel v (y - z) * U p z) μ ∧
      (∫ p, L p * (∫ z, SBM.heatKernel v (y - z) * U p z) ∂μ) ≤
        C * (a + |x - y| + Real.sqrt v) := by
  let H := fun z => SBM.heatKernel v (y - z)
  let F := fun p : Ω × ℝ => H p.2 * (L p.1 * U p.1 p.2)
  have hH₀ (z : ℝ) : 0 ≤ H z := SBM.heatKernel_nonneg _ _
  have hHm : Measurable H := (SBM.continuous_heatKernel hv).measurable.comp (measurable_const.sub measurable_id)
  have hFm : Measurable F := (hHm.comp measurable_snd).mul ((hL.comp measurable_fst).mul hU)
  have hF₀ (p : Ω × ℝ) : 0 ≤ F p := mul_nonneg (hH₀ _) (mul_nonneg (hL₀ _) (hU₀ _ _))
  have hN (z : ℝ) : (∫ p, ‖F (p, z)‖ ∂μ) = H z * ∫ p, L p * U p z ∂μ := by
    simp only [F, Real.norm_of_nonneg (hF₀ (_, z)), integral_const_mul]
  have hN' (z : ℝ) : (∫ p, ‖F (p, z)‖ ∂μ) = ∫ p, F (p, z) ∂μ := by
    simp only [Real.norm_of_nonneg (hF₀ (_, z))]
  have hg := heatKernel_linear_offset (x := x) (y := y) hv ha
  have hI' : Integrable (fun z => C * (H z * (a + |z - x|))) := hg.1.const_mul C
  have hbound (z : ℝ) : (∫ p, F (p, z) ∂μ) ≤ C * (H z * (a + |z - x|)) := by
    rw [← hN', hN, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hM z) (hH₀ z)
  have hFi : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2 ⟨ae_of_all _ fun z => (hI z).const_mul (H z), ?_⟩
    simp_rw [hN']
    refine hI'.mono' (hFm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (integral_nonneg fun p => hF₀ (p, z))]
      exact hbound z
  have hEq (p : Ω) : (∫ z, F (p, z)) = L p * ∫ z, H z * U p z := by
    simp only [F, mul_left_comm (H _) (L _), integral_const_mul]
  refine ⟨by simpa only [hEq] using hFi.integral_prod_left, ?_⟩
  calc
    _ = ∫ z, (∫ p, F (p, z) ∂μ) := by rw [← integral_prod_symm F hFi, integral_prod F hFi]; simp_rw [hEq]; rfl
    _ ≤ ∫ z, C * (H z * (a + |z - x|)) := integral_mono hFi.integral_prod_right hI' hbound
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hg.2 hC

/-- The actual two-time Laplace insertion bound. The earlier weight is
adapted and bounded, the later expectation comes from the conditional
Laplace law, and the spatial estimate required as input is only same-time. -/
theorem two_time_density_le {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y L : Ω → ℝ} (hY : @Measurable Ω ℝ m₀ _ Y) (hYi : Integrable Y μ) (hY₀ : 0 ≤ᵐ[μ] Y)
    (hL : StronglyMeasurable[m] L) (hL₀ : ∀ p, 0 ≤ L p)
    {B : ℝ} (hLB : ∀ p, L p ≤ B)
    {q u ell K C c x y : ℝ} (hq : 0 < q) (hu : 0 < u) (hc : 0 < c)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    {V : ℝ → Ω → ℝ} {D : Ω → ℝ}
    (hV : ∀ s ≥ q, @Measurable Ω ℝ m _ (V s)) (hV₀ : 0 ≤ᵐ[μ] V q)
    (hD : @Measurable Ω ℝ m _ D)
    (hLap : ∀ s ≥ q, μ[(fun p => Real.exp (-(s * Y p))) | m] =ᵐ[μ]
      fun p => Real.exp (-V s p))
    (hDeriv : ∀ᵐ p ∂μ, HasDerivWithinAt (fun s => V s p) (D p) (Ici q) q)
    {U : Ω → ℝ → ℝ} {k : ℝ → ℝ}
    (hU : @Measurable (Ω × ℝ) ℝ (@Prod.instMeasurableSpace _ _ m₀ _) _
      (fun p => U p.1 p.2))
    (hU₀ : ∀ p z, 0 ≤ U p z)
    (hk : ∀ z, 0 ≤ k z ∧ k z ≤ K * u ^ (-(1 / 2 : ℝ)) *
      min 1 ((q ^ 2 * u) ^ (-ell)) * Real.exp (-(c * (y - z) ^ 2 / u)))
    (hPair : ∀ᵐ p ∂μ, D p = ∫ z, k z * U p z)
    (hHeat : ∀ᵐ p ∂μ, Integrable (fun z => SBM.heatKernel (u / (2 * c)) (y - z) * U p z))
    (hI : ∀ z, Integrable (fun p => L p * U p z) μ)
    (hM : ∀ z, (∫ p, L p * U p z ∂μ) ≤ C * (q⁻¹ + |z - x|)) :
    (∫ p, L p * (q ^ (2 * ell) * Y p * Real.exp (-(q * Y p))) ∂μ) ≤
      ((K * Real.sqrt (Real.pi / c)) * u ^ (-ell)) *
        (C * (q⁻¹ + |x - y| + Real.sqrt (u / (2 * c)))) := by
  letI : MeasurableSpace Ω := m₀
  letI : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  let A := (K * Real.sqrt (Real.pi / c)) * u ^ (-ell)
  let H := fun p => ∫ z, SBM.heatKernel (u / (2 * c)) (y - z) * U p z
  let f := fun p => Y p * Real.exp (-(q * Y p))
  let g := fun p => Real.exp (-V q p) * D p
  let Q := q ^ (2 * ell)
  have hA₀ : 0 ≤ A := mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _))
    (Real.rpow_nonneg hu.le _)
  have hQ₀ : 0 ≤ Q := Real.rpow_nonneg hq.le _
  have hg : μ[f | m] =ᵐ[μ] g :=
    conditional_laplace_moment hm hY hYi hY₀ hq.le hV hD hLap hDeriv
  have hLm := (hL.mono hm).measurable
  have hf : Integrable f μ :=
    @integrable_mul_laplace Ω m₀ μ Y Y hYi hY hY₀ q hq.le
  have hfm : Measurable f := hY.mul (measurable_const.mul hY).neg.exp
  have hLf : Integrable (L * f) μ := by
    refine (hf.const_mul B).mono' (hLm.mul hfm).aestronglyMeasurable ?_
    filter_upwards [hY₀] with p hp
    have hp' : 0 ≤ f p := mul_nonneg hp (Real.exp_pos _).le
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hL₀ p) hp')]
    exact mul_le_mul_of_nonneg_right (hLB p) hp'
  have hLg : μ[L * f | m] =ᵐ[μ] L * g :=
    (condExp_mul_of_stronglyMeasurable_left hL hLf hf).trans
      (hg.mono fun p hp => by simp only [Pi.mul_apply, hp])
  have hLI : Integrable (fun p => L p * H p) μ ∧
      (∫ p, L p * H p ∂μ) ≤ C * (q⁻¹ + |x - y| + Real.sqrt (u / (2 * c))) :=
    integral_weighted_heat_le (by positivity) (inv_nonneg.mpr hq.le) hC hLm hU hL₀ hU₀ hI hM
  have hcomp : ∀ᵐ p ∂μ, Q * (L p * g p) ≤ A * (L p * H p) := by
    filter_upwards [hV₀, hPair, hHeat] with p hp hDp hHi
    have hD₀ : 0 ≤ D p := by
      rw [hDp]
      exact integral_nonneg fun z => mul_nonneg (hk z).1 (hU₀ _ _)
    have hexp : Real.exp (-V q p) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    have hKD : Q * D p ≤ A * H p := by
      rw [hDp, show H p = _ from rfl, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg hQ₀
        (mul_nonneg (hk z).1 (hU₀ _ _))) (hHi.const_mul A) (ae_of_all _ fun z => ?_)
      change Q * (k z * U p z) ≤ A * (SBM.heatKernel (u / (2 * c)) (y - z) * U p z)
      simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hk z).2 hQ₀).trans
          (scaled_strength_le_heatKernel hq hu hK hc)) (hU₀ p z)
    have hgd : g p ≤ D p := by
      simpa only [g, one_mul] using mul_le_mul_of_nonneg_right hexp hD₀
    calc
      _ ≤ Q * (L p * D p) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgd (hL₀ p)) hQ₀
      _ = L p * (Q * D p) := by ring
      _ ≤ L p * (A * H p) := mul_le_mul_of_nonneg_left hKD (hL₀ p)
      _ = _ := by ring
  calc
    _ = Q * ∫ p, (L * f) p ∂μ := by rw [← integral_const_mul]; congr 1; ext p; simp only [Pi.mul_apply, f, Q]; ring
    _ = ∫ p, Q * (L p * g p) ∂μ := by
      rw [← integral_condExp hm (f := L * f), ← integral_const_mul]
      exact integral_congr_ae (hLg.mono fun p hp => by simp only [hp, Pi.mul_apply])
    _ ≤ ∫ p, A * (L p * H p) ∂μ := integral_mono_ae
      ((integrable_condExp.congr hLg).const_mul Q) (hLI.1.const_mul A) hcomp
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hLI.2 hA₀

open SBM.SelectionLimit

/-- The weighted field topology gives the pathwise Gaussian pairing
integrability required in the two-time estimate. -/
theorem integrable_heatKernel_fieldValue (w : WeightedProfile) {v : ℝ} (hv : 0 < v)
    (y : ℝ) : Integrable (fun z => SBM.heatKernel v (y - z) * fieldValue w z) := by
  let ν := gaussianReal y ⟨v, hv.le⟩
  have hplus : Integrable (fun z => Real.exp z) ν := by
    simpa only [one_mul] using (integrable_exp_mul_gaussianReal (μ := y) (v := ⟨v, hv.le⟩) 1)
  have hminus : Integrable (fun z => Real.exp (-z)) ν := by
    simpa only [neg_one_mul] using (integrable_exp_mul_gaussianReal (μ := y) (v := ⟨v, hv.le⟩) (-1))
  have hw : Integrable (fieldValue w) ν := by
    refine ((hplus.add hminus).const_mul ‖w‖).mono'
      ((continuous_fieldValue.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (fieldValue_nonneg _ _)]
      refine (fieldValue_le w z).trans ?_
      change Real.exp |z| * ‖w‖ ≤ ‖w‖ * (Real.exp z + Real.exp (-z))
      rw [mul_comm (Real.exp |z|)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_neg hz]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hv' : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact hv.ne' (congrArg NNReal.toReal h)
  rw [show ν = volume.withDensity (gaussianPDF y ⟨v, hv.le⟩) from gaussianReal_of_var_ne_zero _ hv'] at hw
  have hPdf := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF y ⟨v, hv.le⟩) (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hw
  simpa only [SBM.heatKernel_sub_eq_gaussianPDFReal hv, toReal_gaussianPDF, smul_eq_mul] using hPdf

/-- All cuts and the subprobability normalizer decrease the original
one-point insertion. -/
theorem screened_le_base (N : ℕ) {m b q : ℝ} (hq : 0 < q) (c₀ C₀ ell : ℝ)
    (w : WeightedProfile) (x : ℝ) :
    0 ≤ proposalDensity N m b c₀ C₀ q ell w x ∧
      proposalDensity N m b c₀ C₀ q ell w x ≤ baseDensity q ell w x := by
  have hJ : 0 ≤ densityNormalizer q ell w := integral_nonneg fun z => (baseDensity_bounds hq ell w z).1
  have hden : 0 < 1 + densityNormalizer q ell w := by positivity
  obtain ⟨h₀, h₁⟩ := screenCutoff_bounds N m b c₀ C₀ w x
  have hd : 0 ≤ baseDensity q ell w x / (1 + densityNormalizer q ell w) :=
    div_nonneg (baseDensity_bounds hq ell w x).1 hden.le
  change 0 ≤ baseDensity q ell w x / (1 + densityNormalizer q ell w) *
      screenCutoff N m b c₀ C₀ w x ∧ _ ≤ _
  refine ⟨mul_nonneg hd h₀, ?_⟩
  exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ hd :
    _ ≤ baseDensity q ell w x / (1 + densityNormalizer q ell w)).trans
      (div_le_self (baseDensity_bounds hq ell w x).1 (by linarith))

private theorem continuous_profile_at (z : ℝ) :
    Continuous (fun w : WeightedProfile => (w, z)) :=
  continuous_id.prodMk continuous_const

private theorem continuous_base_at (q ell z : ℝ) :
    Continuous (fun w : WeightedProfile => baseDensity q ell w z) := by
  simpa only [Function.comp_apply] using
    (continuous_baseDensity q ell).comp (continuous_profile_at z)

private theorem continuous_field_at (z : ℝ) :
    Continuous (fun w : WeightedProfile => fieldValue w z) := by
  simpa only [Function.comp_apply] using continuous_fieldValue.comp (continuous_profile_at z)

/-- Transfer the two-time insertion estimate to the product of the
actual screened proposal densities. -/
theorem integral_screened_pair_le {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W₀ W₁ : Ω → WeightedProfile} (hW₀ : Measurable W₀) (hW₁ : Measurable W₁)
    (N : ℕ) {m b q : ℝ} (hq : 0 < q)
    (c₀ C₀ ell x y : ℝ) :
    (∫ p, proposalDensity N m b c₀ C₀ q ell (W₀ p) x *
      proposalDensity N m b c₀ C₀ q ell (W₁ p) y ∂μ) ≤
    ∫ p, baseDensity q ell (W₀ p) x * baseDensity q ell (W₁ p) y ∂μ := by
  have hmeas (W : Ω → WeightedProfile) (hW : Measurable W) (z : ℝ) :
      Measurable (fun p => baseDensity q ell (W p) z) :=
    (continuous_base_at q ell z).measurable.comp hW
  have hI (W : Ω → WeightedProfile) (hW : Measurable W) (z : ℝ) :
      Integrable (fun p => baseDensity q ell (W p) z) μ := by
    refine (integrable_const (q ^ (2 * ell) / q)).mono' (hmeas W hW z).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (baseDensity_bounds hq ell (W p) z).1]
      exact (baseDensity_bounds hq ell (W p) z).2
  have hprod : Integrable (fun p => baseDensity q ell (W₀ p) x * baseDensity q ell (W₁ p) y) μ := by
    refine ((hI W₁ hW₁ y).const_mul (q ^ (2 * ell) / q)).mono'
      ((hmeas W₀ hW₀ x).mul (hmeas W₁ hW₁ y)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      obtain ⟨hx₀, hx₁⟩ := baseDensity_bounds hq ell (W₀ p) x
      rw [Real.norm_of_nonneg (mul_nonneg hx₀ (baseDensity_bounds hq ell _ _).1)]
      exact mul_le_mul_of_nonneg_right hx₁ (baseDensity_bounds hq ell _ _).1
  refine integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg
    (screened_le_base N (m := m) (b := b) hq c₀ C₀ ell (W₀ p) x).1
    (screened_le_base N (m := m) (b := b) hq c₀ C₀ ell (W₁ p) y).1) hprod ?_
  exact ae_of_all _ fun p => mul_le_mul
    (screened_le_base N hq c₀ C₀ ell (W₀ p) x).2
    (screened_le_base N hq c₀ C₀ ell (W₁ p) y).2
    (screened_le_base N hq c₀ C₀ ell (W₁ p) y).1 (baseDensity_bounds hq ell _ _).1

/-- At the proposal strength, the two offsets and the normalized
Gaussian standard deviation give the archive's parabolic factor.
The constant is independent of the strength and lag. -/
theorem grid_lag_bound {m u K C c x y ell : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ((K * Real.sqrt (Real.pi / c)) * u ^ (-ell)) *
        (C * ((m ^ (-(1 / 2 : ℝ)))⁻¹ + |x - y| + Real.sqrt (u / (2 * c)))) ≤
      ((K * Real.sqrt (Real.pi / c) * C) * max 1 (Real.sqrt (2 * c))⁻¹) * u ^ (-ell) *
        (Real.sqrt m + |x - y| + Real.sqrt u) := by
  have hsqrt : Real.sqrt (u / (2 * c)) = Real.sqrt u * (Real.sqrt (2 * c))⁻¹ := by
    rw [Real.sqrt_div hu.le, div_eq_mul_inv]
  rw [Real.rpow_neg hm.le, inv_inv, ← Real.sqrt_eq_rpow, hsqrt]
  let D := max (1 : ℝ) (Real.sqrt (2 * c))⁻¹
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : (Real.sqrt (2 * c))⁻¹ ≤ D := le_max_right _ _
  have hb : Real.sqrt m + |x - y| + Real.sqrt u * (Real.sqrt (2 * c))⁻¹ ≤
      D * (Real.sqrt m + |x - y| + Real.sqrt u) := by
    have hleft := mul_le_mul_of_nonneg_right hD (add_nonneg (Real.sqrt_nonneg m) (abs_nonneg (x - y)))
    have hright := mul_le_mul_of_nonneg_left hD' (Real.sqrt_nonneg u)
    rw [mul_add, mul_comm D (Real.sqrt u)]
    simpa only [one_mul] using add_le_add hleft hright
  have hfac : 0 ≤ K * Real.sqrt (Real.pi / c) * C * u ^ (-ell) :=
    mul_nonneg (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) hC) (Real.rpow_nonneg hu.le _)
  calc
    _ = (K * Real.sqrt (Real.pi / c) * C * u ^ (-ell)) *
      (Real.sqrt m + |x - y| + Real.sqrt u * (Real.sqrt (2 * c))⁻¹) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hb hfac using 1
      dsimp [D]
      ring

/-- Two-time estimate at the archived proposal strength. The constant
is uniform in the grid scale, lag, positions and screen cutoffs. This is
the pointwise density input to the fixed-grid close-pair summation. -/
theorem screened_two_time_grid_density_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : MeasurableSpace Ω} (hg : g ≤ m₀)
    {W₀ W₁ : Ω → WeightedProfile} (hW₀ : @Measurable Ω WeightedProfile g _ W₀)
    (hW₁ : @Measurable Ω WeightedProfile m₀ _ W₁)
    (N : ℕ) {m b u ell K C c x y : ℝ} (hm : 0 < m)
    (hu : 0 < u) (hc : 0 < c) (hK : 0 ≤ K) (hC : 0 ≤ C) (c₀ C₀ : ℝ)
    (q : ℝ) (hq : q = m ^ (-(1 / 2 : ℝ)))
    (hYi : Integrable (fun p => fieldValue (W₁ p) y) μ)
    {V : ℝ → Ω → ℝ} {D : Ω → ℝ} {k : ℝ → ℝ}
    (hV : ∀ s ≥ q, @Measurable Ω ℝ g _ (V s)) (hV₀ : 0 ≤ᵐ[μ] V q)
    (hD : @Measurable Ω ℝ g _ D)
    (hLap : ∀ s ≥ q, μ[(fun p => Real.exp (-(s * fieldValue (W₁ p) y))) | g] =ᵐ[μ]
      fun p => Real.exp (-V s p))
    (hDeriv : ∀ᵐ p ∂μ, HasDerivWithinAt (fun s => V s p) (D p) (Ici q) q)
    (hk : ∀ z, 0 ≤ k z ∧ k z ≤ K * u ^ (-(1 / 2 : ℝ)) *
      min 1 ((q ^ 2 * u) ^ (-ell)) * Real.exp (-(c * (y - z) ^ 2 / u)))
    (hPair : ∀ᵐ p ∂μ, D p = ∫ z, k z * fieldValue (W₀ p) z)
    (hI : ∀ z, Integrable (fun p => baseDensity q ell (W₀ p) x * fieldValue (W₀ p) z) μ)
    (hM : ∀ z, (∫ p, baseDensity q ell (W₀ p) x * fieldValue (W₀ p) z ∂μ) ≤
      C * (q⁻¹ + |z - x|)) :
    (∫ p, proposalDensity N m b c₀ C₀ q ell (W₀ p) x *
      proposalDensity N m b c₀ C₀ q ell (W₁ p) y ∂μ) ≤
      ((K * Real.sqrt (Real.pi / c) * C) * max 1 (Real.sqrt (2 * c))⁻¹) * u ^ (-ell) *
        (Real.sqrt m + |x - y| + Real.sqrt u) := by
  letI : MeasurableSpace Ω := m₀
  have hq₀ : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hm _
  have hL : StronglyMeasurable[g] (fun p => baseDensity q ell (W₀ p) x) :=
    ((continuous_base_at q ell x).measurable.comp hW₀).stronglyMeasurable
  have hY : Measurable (fun p => fieldValue (W₁ p) y) :=
    (continuous_field_at y).measurable.comp hW₁
  have hW₀' : Measurable W₀ := hW₀.mono hg le_rfl
  have hEval : Measurable (fun p : WeightedProfile × ℝ => fieldValue p.1 p.2) :=
    continuous_fieldValue.measurable
  have hMap : Measurable (fun p : Ω × ℝ => (W₀ p.1, p.2)) :=
    (hW₀'.comp measurable_fst).prodMk measurable_snd
  have hU : Measurable (fun p : Ω × ℝ => fieldValue (W₀ p.1) p.2) := by
    simpa only [Function.comp_apply] using hEval.comp hMap
  have hH (p : Ω) : Integrable
      (fun z => SBM.heatKernel (u / (2 * c)) (y - z) * fieldValue (W₀ p) z) :=
    integrable_heatKernel_fieldValue (W₀ p) (by positivity) y
  have hBase :
      (∫ p, baseDensity q ell (W₀ p) x * baseDensity q ell (W₁ p) y ∂μ) ≤
        (K * Real.sqrt (Real.pi / c) * u ^ (-ell)) *
          (C * (q⁻¹ + |x - y| + Real.sqrt (u / (2 * c)))) := by
    simpa only [baseDensity, neg_mul] using
      (two_time_density_le (μ := μ) (L := fun p => baseDensity q ell (W₀ p) x)
        (Y := fun p => fieldValue (W₁ p) y) (U := fun p z => fieldValue (W₀ p) z)
        (x := x) (y := y) (ell := ell) (m := g)
        hg hY hYi (ae_of_all μ fun p => fieldValue_nonneg (W₁ p) y)
        hL (fun p => (baseDensity_bounds hq₀ ell (W₀ p) x).1)
        (fun p => (baseDensity_bounds hq₀ ell (W₀ p) x).2)
        hq₀ hu hc hK hC hV hV₀ hD hLap hDeriv hU (fun p z => fieldValue_nonneg (W₀ p) z)
        hk hPair (ae_of_all μ hH) hI hM)
  have hScreen :=
    integral_screened_pair_le (μ := μ) (m := m) (b := b) hW₀' hW₁ N hq₀ c₀ C₀ ell x y
  refine hScreen.trans (hBase.trans ?_)
  rw [hq]
  exact grid_lag_bound hm hu hK hC

end SBM.SelectionTwoTimeLaplace
