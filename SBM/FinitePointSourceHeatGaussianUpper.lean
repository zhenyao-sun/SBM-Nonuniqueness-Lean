import SBM.FinitePointSourceHeatComposition
import SBM.PointSourcePhysicalUniformComparison
import SBM.PointSourceLogarithmicMassSmoothing

open MeasureTheory Set
open scoped NNReal

namespace SBM

private theorem physical_integral_to_relative (K : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    {a : ℝ} (ha : 0 < a) :
    (∫ y, K y * f (a, y)) = ∫ y, K (Real.sqrt a * y) * logarithmicHeatProfile f a y
      ∂pointSourceStandardGaussian := by
  let b := Real.sqrt a
  have hb := Real.sqrt_pos.mpr ha
  rw [integral_pointSourceStandardGaussian]
  have he (y : ℝ) : heatKernel 1 y * (K (b * y) * logarithmicHeatProfile f a y) =
      b * (K (b * y) * f (a, b * y)) := by
    change _ * (_ * (b * f (a, b * y) / _)) = _
    field_simp [(heatKernel_pos zero_lt_one y).ne']
  change _ = ∫ y, heatKernel 1 y * (K (b * y) * logarithmicHeatProfile f a y)
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun y => K y * f (a, y)), abs_of_pos (inv_pos.mpr hb),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

private theorem gaussian_memLp_from_heat_envelope {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) {a b y : ℝ} (ha : 0 < a) (hba : b < a)
    (hy : |y / Real.sqrt a| ≤ 1) (hvar₀ : 1 / 2 ≤ (a - b) / a) (hvar₁ : (a - b) / a ≤ 1)
    (hp : ∀ z, |f (a, z)| ≤ heatKernel (a - b) (z - y))
    {C : ℝ}
    (hC : ∀ {m v : ℝ}, |m| ≤ 1 → 1 / 2 ≤ v → v ≤ 1 →
      Integrable (fun x => pointSourceRelativeGaussian m v x ^ 2) pointSourceStandardGaussian ∧
        (∫ x, pointSourceRelativeGaussian m v x ^ 2 ∂pointSourceStandardGaussian) ≤ C) :
    ∃ h : MemLp (logarithmicHeatProfile f a) 2 pointSourceStandardGaussian,
      ‖h.toLp (logarithmicHeatProfile f a)‖ ≤ Real.sqrt C := by
  let r := Real.sqrt a
  let g := pointSourceRelativeGaussian (y / r) ((a - b) / a)
  have hr := Real.sqrt_pos.mpr ha
  have hv := div_pos (sub_pos.mpr hba) ha
  have hm : Measurable (logarithmicHeatProfile f a) :=
    ((hf.comp (measurable_const.prodMk (measurable_const.mul measurable_id))).const_mul _).div
      (continuous_heatKernel zero_lt_one).measurable
  have hg : Measurable g :=
    ((continuous_heatKernel hv).measurable.comp (measurable_id.sub_const _)).div
      (continuous_heatKernel zero_lt_one).measurable
  obtain ⟨hi, hic⟩ := hC hy hvar₀ hvar₁
  have hI : MemLp g 2 pointSourceStandardGaussian :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hi
  have hb (z : ℝ) : |logarithmicHeatProfile f a z| ≤ g z := by
    change |r * f (a, r * z) / heatKernel 1 z| ≤
      heatKernel ((a - b) / a) (z - y / r) / heatKernel 1 z
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (heatKernel_pos zero_lt_one _)]
    apply div_le_div_of_nonneg_right _ (heatKernel_nonneg _ _)
    refine (mul_le_mul_of_nonneg_left (hp _) hr.le).trans_eq ?_
    rw [heatKernel_sq_scale hr hv, show r ^ 2 = a from Real.sq_sqrt ha.le, div_mul_cancel₀ _ ha.ne',
      mul_sub, mul_div_cancel₀ _ hr.ne']
  have h := hI.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hsq : ‖hI.toLp g‖ ^ 2 ≤ C := by
    rw [gaussianL2_norm_sq]
    exact (integral_congr_ae (hI.coeFn_toLp.mono fun z hz => congrArg (fun x : ℝ => x ^ 2) hz)).trans_le hic
  have hn := norm_gaussianL2_le_of_ae_bound (c := 1) zero_le_one (u := h.toLp _) (v := hI.toLp g)
    (by
      filter_upwards [h.coeFn_toLp, hI.coeFn_toLp] with z hz hz'
      rw [hz, hz', one_mul, abs_of_nonneg ((abs_nonneg _).trans (hb z))]
      exact hb z)
  refine ⟨h, ?_⟩
  rw [one_mul] at hn
  exact hn.trans (by
    have hC₀ := (sq_nonneg ‖hI.toLp g‖).trans hsq
    nlinarith [Real.sq_sqrt hC₀, Real.sqrt_nonneg C, norm_nonneg (hI.toLp g)])

private theorem integrable_kernel_product {q a c s : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hac : a < c) (hcs : c < s) {v : ℝ × ℝ → ℝ}
    (hv : IsPointSourceLimit q 0 v) (y x : ℝ) :
    Integrable (fun z => finitePointSourceKilledHeatKernel v c s z x *
      finitePointSourceKilledHeatKernel v a c y z) := by
  have hc := ha.trans_lt hac
  obtain ⟨C, _, hC⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope (T := c) hq ha hv
  obtain ⟨D, hD, hD'⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope (T := s) hq hc.le hv
  refine ((integrable_heatKernel_mul_heatKernel (sub_pos.mpr hcs) (sub_pos.mpr hac)
    x y).const_mul (D * C)).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (((measurable_finitePointSourceKilledHeatKernel_joint hq hc.le hv).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
      ((measurable_finitePointSourceKilledHeatKernel_joint hq ha hv).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hD' s ⟨hcs, le_rfl⟩ z x) (hC c ⟨hac, le_rfl⟩ y z) (abs_nonneg _)
      (mul_nonneg hD.le (heatKernel_nonneg _ _))).trans_eq (by ring)

/-- Spectral norm decay for a finite-kernel segment, given the pointwise
finite-to-stationary comparison on that segment. -/
theorem finitePointSourceKilledHeatKernel_relative_L2_of_comparison
    {F : ℝ → ℝ} (hF : Measurable F) {B ell K q b a s : ℝ}
    (hFB : ∀ x, F x ∈ Icc 0 B)
    (hNorm : ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF hFB t‖ = Real.exp (-ell * (t : ℝ)))
    (hK : 0 ≤ K) (hq : 0 ≤ q) (hb : 0 ≤ b) (hba : b < a) (has : a < s)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (y : ℝ)
    (h0 : ∀ z, 0 ≤ finitePointSourceKilledHeatKernel v b a y z)
    (h1 : ∀ z, 0 ≤ finitePointSourceKilledHeatKernel v b s y z)
    (hM : ∀ z x, finitePointSourceKilledHeatKernel v a s z x ≤
      K * pointSourcePhysicalStationaryKernel F B a s z x)
    {U : ℝ × ℝ → ℝ}
    (hU : U = fun p => finitePointSourceKilledHeatKernel v b p.1 y p.2)
    (hf : MemLp (logarithmicHeatProfile U a) 2 pointSourceStandardGaussian) :
    ∃ h : MemLp (logarithmicHeatProfile U s) 2 pointSourceStandardGaussian,
      ‖h.toLp (logarithmicHeatProfile U s)‖ ≤
        K * (a / s) ^ ell * ‖hf.toLp (logarithmicHeatProfile U a)‖ := by
  let r := Real.log s - Real.log a
  have ha := hb.trans_lt hba
  have hs := ha.trans has
  have hr := sub_pos.mpr (Real.log_lt_log ha has)
  let P := ouKilledL2Operator hF hFB hr (hf.toLp (logarithmicHeatProfile U a))
  let W (x : ℝ) := ∫ z, ouKilledReferenceKernel F B r x z * logarithmicHeatProfile U a z
    ∂pointSourceStandardGaussian
  have hUa (x : ℝ) : 0 ≤ logarithmicHeatProfile U a x := by
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by rw [hU]; exact h0 _)) (heatKernel_nonneg _ _)
  have hUs (x : ℝ) : 0 ≤ logarithmicHeatProfile U s x := by
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by rw [hU]; exact h1 _)) (heatKernel_nonneg _ _)
  have hW (x : ℝ) : 0 ≤ W x := integral_nonneg fun z =>
    mul_nonneg ((mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos hr x z).le).trans
      (ouKilledReferenceKernel_bounds hF hFB hr x z).1) (hUa z)
  have hP : ∀ᵐ x ∂pointSourceStandardGaussian, P x = W x := by
    filter_upwards [ouKilledL2Operator_apply_ae hF hFB hr (hf.toLp (logarithmicHeatProfile U a))] with x hx
    rw [show P x = _ from hx]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])
  have hbound (x : ℝ) : logarithmicHeatProfile U s x ≤ K * W x := by
    let Z := Real.sqrt s * x
    let J (z : ℝ) := K * pointSourcePhysicalStationaryKernel F B a s z Z
    have hnorm : Real.sqrt s * (∫ z, J z * U (a, z)) / heatKernel 1 x = K * W x := by
      rw [physical_integral_to_relative J U ha]
      have hJ (z : ℝ) : J (Real.sqrt a * z) =
          (K * (heatKernel 1 x / Real.sqrt s)) * ouKilledReferenceKernel F B r x z := by
        simp only [J, Z, pointSourcePhysicalStationaryKernel, r,
          mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs).ne',
          mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ha).ne', mul_assoc]
      simp_rw [hJ, mul_assoc, integral_const_mul]
      change Real.sqrt s * (K * (heatKernel 1 x / Real.sqrt s * W x)) /
        heatKernel 1 x = K * W x
      field_simp [(Real.sqrt_pos.mpr hs).ne', (heatKernel_pos zero_lt_one x).ne']
    have hInt : Integrable (fun z => J z * U (a, z)) := by
      obtain ⟨C, hC, hCb⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope
        (a := b) (T := a) hq hb hv
      refine ((integrable_heatKernel_mul_heatKernel (sub_pos.mpr has) (sub_pos.mpr hba)
        Z y).const_mul (K * C)).mono' ?_ (ae_of_all _ fun z => ?_)
      · have hJm : Measurable J := by
          have harg : Measurable (fun z => (r, Z / Real.sqrt s, z / Real.sqrt a)) :=
            measurable_const.prodMk (measurable_const.prodMk (measurable_id.div_const _))
          change Measurable (fun z => K * ((heatKernel 1 (Z / Real.sqrt s) / Real.sqrt s) *
            ouKilledReferenceKernel F B r (Z / Real.sqrt s) (z / Real.sqrt a)))
          exact (((measurable_ouKilledReferenceKernel hF hFB).comp harg).const_mul _).const_mul _
        have hUm : Measurable (fun z => U (a, z)) := by
          rw [hU]
          exact (measurable_finitePointSourceKilledHeatKernel_joint hq hb hv).comp
            (measurable_const.prodMk (measurable_id.prodMk measurable_const))
        exact (hJm.mul hUm).aestronglyMeasurable
      · have hJ0 : 0 ≤ J z := mul_nonneg hK
          (pointSourcePhysicalStationaryKernel_bounds hF hFB ha has z Z).1.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJ0, hU]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left
          (pointSourcePhysicalStationaryKernel_bounds hF hFB ha has z Z).2 hK)
          (hCb a ⟨hba, le_rfl⟩ y z) (abs_nonneg _)
          (mul_nonneg hK (heatKernel_nonneg _ _))).trans_eq (by ring)
    change Real.sqrt s * U (s, Z) / heatKernel 1 x ≤ _
    rw [← hnorm, hU]
    dsimp only
    rw [finitePointSourceKilledHeatKernel_comp hq hb hba has hv y Z]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (integral_mono (integrable_kernel_product hq hb hba has hv y Z) (by simpa only [hU] using hInt)
          (fun z => mul_le_mul_of_nonneg_right (hM z Z) (h0 z))) (Real.sqrt_nonneg _))
      (heatKernel_nonneg _ _)
  have hm : Measurable (logarithmicHeatProfile U s) := by
    rw [hU]
    exact (((measurable_finitePointSourceKilledHeatKernel_joint hq hb hv).comp
      (measurable_const.prodMk ((measurable_const.mul measurable_id).prodMk
        measurable_const))).const_mul _).div (continuous_heatKernel zero_lt_one).measurable
  have hh : ∀ᵐ x ∂pointSourceStandardGaussian,
      |logarithmicHeatProfile U s x| ≤ K * |P x| := by
    filter_upwards [hP] with x hx
    rw [hx, abs_of_nonneg (hUs x), abs_of_nonneg (hW x)]
    exact hbound x
  have h := ((Lp.memLp P).abs.const_mul K).mono' hm.aestronglyMeasurable
    (hh.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
  refine ⟨h, ?_⟩
  have hbP := norm_gaussianL2_le_of_ae_bound hK
    (u := h.toLp _) (v := P) (by filter_upwards [h.coeFn_toLp, hh] with x hx hx'; simpa only [hx] using hx')
  have hTop := hNorm (⟨r, hr.le⟩ : ℝ≥0)
  rw [ouKilledL2Semigroup_of_pos hF hFB (t := (⟨r, hr.le⟩ : ℝ≥0)) (show 0 < r from hr)] at hTop
  change ‖ouKilledL2Operator hF hFB hr‖ = Real.exp (-ell * r) at hTop
  have hrpow : Real.exp (-ell * r) = (a / s) ^ ell := by
    rw [Real.rpow_def_of_pos (div_pos ha hs), Real.log_div ha.ne' hs.ne']
    congr 1
    dsimp [r]
    ring
  have hb' := (ouKilledL2Operator hF hFB hr).le_opNorm (hf.toLp (logarithmicHeatProfile U a))
  change ‖P‖ ≤ _ at hb'
  rw [hTop, hrpow] at hb'
  exact hbP.trans ((mul_le_mul_of_nonneg_left hb' hK).trans_eq (by rw [mul_assoc]))

/-- Terminal smoothing after the exact principal L² decay. The free
Gaussian on the pre-spectral slab controls the input and the final
half-step supplies the Gaussian factor in the endpoint. -/
theorem finitePointSourceKilledHeatKernel_gaussian_upper_of_comparison
    {F : ℝ → ℝ} (hF : Measurable F) {B ell K q b a s : ℝ}
    (hFB : ∀ x, F x ∈ Icc 0 B)
    (hNorm : ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF hFB t‖ = Real.exp (-ell * (t : ℝ)))
    (hK : 0 ≤ K) (hq : 0 ≤ q) (hb : 0 ≤ b) (hba : b < a) (has : a < s / 2)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (y x : ℝ)
    (hy : |y / Real.sqrt a| ≤ 1) (hv₀ : 1 / 2 ≤ (a - b) / a) (hv₁ : (a - b) / a ≤ 1)
    (h0 : ∀ z, finitePointSourceKilledHeatKernel v b a y z ∈
      Icc 0 (heatKernel (a - b) (z - y)))
    (h1 : ∀ z, 0 ≤ finitePointSourceKilledHeatKernel v b (s / 2) y z)
    (hMid : ∀ z w, finitePointSourceKilledHeatKernel v a (s / 2) z w ≤
      K * pointSourcePhysicalStationaryKernel F B a (s / 2) z w)
    (hEnd : ∀ z, finitePointSourceKilledHeatKernel v (s / 2) s z x ≤
      heatKernel (s / 2) (x - z))
    {C : ℝ} (hC : ∀ {m v : ℝ}, |m| ≤ 1 → 1 / 2 ≤ v → v ≤ 1 →
      Integrable (fun x => pointSourceRelativeGaussian m v x ^ 2) pointSourceStandardGaussian ∧
        (∫ x, pointSourceRelativeGaussian m v x ^ 2 ∂pointSourceStandardGaussian) ≤ C) :
    finitePointSourceKilledHeatKernel v b s y x ≤
      Real.sqrt (heatKernel s 0 * heatKernel (3 * s / 4) x) *
        (K * (a / (s / 2)) ^ ell * Real.sqrt C) := by
  have ha := hb.trans_lt hba
  have hS : 0 < s := by linarith
  have ht : s / 2 < s := by linarith
  let U (p : ℝ × ℝ) := finitePointSourceKilledHeatKernel v b p.1 y p.2
  have hUm : Measurable U := (measurable_finitePointSourceKilledHeatKernel_joint hq hb hv).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  obtain ⟨hA, hAn⟩ := gaussian_memLp_from_heat_envelope hUm ha hba hy hv₀ hv₁
    (fun z => by rw [abs_of_nonneg (h0 z).1]; exact (h0 z).2) hC
  obtain ⟨hT, hTn⟩ := finitePointSourceKilledHeatKernel_relative_L2_of_comparison
    hF hFB hNorm hK hq hb hba has hv y (fun z => (h0 z).1) h1 hMid rfl hA
  have hN : ‖hT.toLp (logarithmicHeatProfile U (s / 2))‖ =
      Real.sqrt (∫ z, logarithmicHeatProfile U (s / 2) z ^ 2 ∂pointSourceStandardGaussian) := by
    have he := gaussianL2_norm_sq (hT.toLp (logarithmicHeatProfile U (s / 2)))
    rw [integral_congr_ae (hT.coeFn_toLp.mono fun z hz => by rw [hz])] at he
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨D, _, hD⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope
    (a := b) (T := s / 2) hq hb hv
  have hInt : Integrable (fun z => heatKernel (s / 2) (x - z) * U (s / 2, z)) := by
    refine ((integrable_heatKernel_mul_heatKernel (show 0 < s / 2 by positivity) (sub_pos.mpr (hba.trans has))
      x y).const_mul D).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((((continuous_heatKernel (by positivity : 0 < s / 2)).measurable.comp
        (measurable_const.sub measurable_id)).mul
        (hUm.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_left (hD (s / 2) ⟨hba.trans has, le_rfl⟩ y z)
        (heatKernel_nonneg _ _)).trans_eq (by ring)
  calc
    _ = ∫ z, finitePointSourceKilledHeatKernel v (s / 2) s z x * U (s / 2, z) :=
      finitePointSourceKilledHeatKernel_comp hq hb (hba.trans has) ht hv y x
    _ ≤ ∫ z, heatKernel (s / 2) (x - z) * U (s / 2, z) :=
      integral_mono (integrable_kernel_product hq hb (hba.trans has) ht hv y x) hInt
        (fun z => mul_le_mul_of_nonneg_right (hEnd z) (h1 z))
    _ = ∫ z, heatKernel (s / 2) (x - Real.sqrt (s / 2) * z) * logarithmicHeatProfile U (s / 2) z
        ∂pointSourceStandardGaussian :=
      physical_integral_to_relative _ U (by positivity)
    _ ≤ Real.sqrt (heatKernel s 0 * heatKernel (3 * s / 4) x) *
        ‖hT.toLp (logarithmicHeatProfile U (s / 2))‖ := by
      rw [hN]
      exact (le_abs_self _).trans (abs_integral_lastHalfHeatKernel_mul_le hS x hT)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hTn.trans (mul_le_mul_of_nonneg_left hAn
        (mul_nonneg hK (Real.rpow_nonneg (div_nonneg ha.le (by positivity)) _))))
      (Real.sqrt_nonneg _)

end SBM
