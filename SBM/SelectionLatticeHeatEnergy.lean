import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace SBM.SelectionLatticeHeatEnergy

open MeasureTheory Set AddCircle
open scoped ENNReal ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The multiplier of the centered nearest-neighbor difference operator with
generator scale (1/(2h^2)), on the unit frequency circle. -/
noncomputable def multiplier (h t : ℝ) (u : AddCircle (1 : ℝ)) : ℂ :=
  Real.exp (-(t / h ^ 2) * (1 - ((fourier (T := 1) 1) u).re))

/-- The integer-indexed heat row obtained by Fourier inversion. -/
noncomputable def row (h t : ℝ) (n : ℤ) : ℂ :=
  fourierCoeff (multiplier h t) n

private theorem continuous_multiplier_prod (h : ℝ) :
    Continuous (fun z : ℝ × AddCircle (1 : ℝ) => multiplier h z.1 z.2) :=
  Complex.continuous_ofReal.comp <| Real.continuous_exp.comp <|
    ((continuous_fst.div_const (h ^ 2)).neg.mul (continuous_const.sub
      (Complex.continuous_re.comp ((fourier (T := 1) 1).continuous.comp continuous_snd))))

private theorem continuous_multiplier (h t : ℝ) : Continuous (multiplier h t) :=
  Complex.continuous_ofReal.comp <| Real.continuous_exp.comp <|
    continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp (fourier (T := 1) 1).continuous))

private noncomputable def continuousMultiplier (h t : ℝ) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨multiplier h t, continuous_multiplier h t⟩

/-- Parseval identifies the discrete row energy with the integral of the squared multiplier. -/
theorem row_parseval (h t : ℝ) :
    ∑' n : ℤ, ‖row h t n‖ ^ 2 =
      ∫ u : AddCircle (1 : ℝ), ‖multiplier h t u‖ ^ 2 ∂haarAddCircle := by
  let f := continuousMultiplier h t
  let F := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f
  have hcoeff (n : ℤ) : fourierCoeff F n = row h t n := fourierCoeff_toLp f n
  have heq : (F : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] f :=
    ContinuousMap.coeFn_toAEEqFun haarAddCircle f
  simp_rw [← hcoeff]
  exact (tsum_sq_fourierCoeff F).trans <|
    integral_congr_ae (heq.mono fun _ hu => by dsimp only; rw [hu]; rfl)

private theorem cosine_gap {u : ℝ} (hu : u ∈ Icc (-(1 / 2)) (1 / 2)) :
    8 * u ^ 2 ≤ 1 - Real.cos (2 * Real.pi * u) := by
  have hhalf : 2 * |u| ≤ 1 := by
    have habs : |u| ≤ 1 / 2 := abs_le.mpr hu
    linarith
  have hs := Real.le_sin_mul (x := 2 * |u|) (by positivity) hhalf
  rw [show Real.pi / 2 * (2 * |u|) = Real.pi * |u| by ring] at hs
  have hsq := mul_le_mul hs hs (by positivity : 0 ≤ 2 * |u|)
    ((by positivity : 0 ≤ 2 * |u|).trans hs)
  have hcos : Real.cos (2 * Real.pi * u) = Real.cos (2 * (Real.pi * |u|)) := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]; ring_nf
    · rw [abs_of_nonpos h, show 2 * (Real.pi * -u) = -(2 * Real.pi * u) by ring,
        Real.cos_neg]
  rw [hcos, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * |u|), sq_abs u]

private theorem norm_multiplier_coe (h t u : ℝ) :
    ‖multiplier h t (u : AddCircle (1 : ℝ))‖ ^ 2 =
      Real.exp (-(2 * (t / h ^ 2)) * (1 - Real.cos (2 * Real.pi * u))) := by
  have hre : ((fourier (T := 1) 1) (u : AddCircle (1 : ℝ))).re = Real.cos (2 * Real.pi * u) := by
    rw [fourier_coe_apply, Complex.exp_re]
    simp [Complex.mul_im]
  rw [multiplier, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hre, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Squared row energy per cell length, uniformly in the mesh size. -/
theorem normalized_row_energy_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    (∑' n : ℤ, ‖row h t n‖ ^ 2) / h ≤ Real.sqrt Real.pi / (4 * Real.sqrt t) := by
  let g : ℝ → ℝ := fun u => Real.exp (-(16 * t / h ^ 2) * u ^ 2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by positivity)
  let f : AddCircle (1 : ℝ) → ℝ := fun u => ‖multiplier h t u‖ ^ 2
  have hfund :
      ∫ u, f u ∂(haarAddCircle (T := 1)) =
        ∫ u in Ioc (-(1 / 2 : ℝ)) (1 / 2), f (u : AddCircle (1 : ℝ)) := by
    have h := AddCircle.intervalIntegral_preimage 1 (-(1 / 2 : ℝ)) f
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      intervalIntegral.integral_of_le (by norm_num)] at h
    exact h.symm
  have hf : IntegrableOn (fun u : ℝ => f (u : AddCircle (1 : ℝ))) (Ioc (-(1 / 2 : ℝ)) (1 / 2)) :=
    ((continuous_multiplier h t).norm.pow 2 |>.comp (AddCircle.continuous_mk' (1 : ℝ)) |> Continuous.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hle :
      (∫ u in Ioc (-(1 / 2 : ℝ)) (1 / 2), f (u : AddCircle (1 : ℝ))) ≤ ∫ u, g u := by
    calc
      _ ≤ ∫ u in Ioc (-(1 / 2 : ℝ)) (1 / 2), g u := by
        apply integral_mono_ae hf hg.integrableOn
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        change ‖multiplier h t (u : AddCircle (1 : ℝ))‖ ^ 2 ≤ g u
        rw [norm_multiplier_coe, Real.exp_le_exp]
        have hc := cosine_gap (show u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) from ⟨hu.1.le, hu.2⟩)
        calc
          _ ≤ -(2 * (t / h ^ 2)) * (8 * u ^ 2) :=
            mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr (by positivity))
          _ = _ := by ring
      _ ≤ _ := setIntegral_le_integral hg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hgauss : (∫ u, g u) = h * (Real.sqrt Real.pi / (4 * Real.sqrt t)) := by
    dsimp [g]
    rw [integral_gaussian, Real.sqrt_div Real.pi_nonneg,
      Real.sqrt_div (by positivity : 0 ≤ 16 * t), Real.sqrt_mul (by norm_num : 0 ≤ (16 : ℝ)),
      Real.sqrt_sq hh.le, show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [hh.ne', (Real.sqrt_pos.2 ht).ne']
  apply (div_le_iff₀ hh).2
  rw [row_parseval]
  change (∫ u, f u ∂haarAddCircle) ≤ _
  rw [hfund, mul_comm]
  exact hle.trans_eq hgauss

private theorem measurable_row_energy (h : ℝ) :
    Measurable (fun t : ℝ => (∑' n : ℤ, ‖row h t n‖ ^ 2) / h) := by
  simp_rw [row_parseval]
  have hm := ((continuous_multiplier_prod h).norm.pow 2).stronglyMeasurable
  exact hm.integral_prod_right'.measurable.div_const h

/-- The recent-lag energy is integrable, uniformly bounded by a constant
times the square root of the length of the lag window. -/
theorem normalized_recent_row_energy {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) :
    IntegrableOn (fun t : ℝ => (∑' n : ℤ, ‖row h t n‖ ^ 2) / h) (Ioc 0 δ) ∧
      (∫ t in Ioc 0 δ, (∑' n : ℤ, ‖row h t n‖ ^ 2) / h) ≤
        Real.sqrt Real.pi / 2 * Real.sqrt δ := by
  let g := fun t : ℝ => (Real.sqrt Real.pi / 4) * t ^ (-(1 / 2) : ℝ)
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg : IntegrableOn g (Ioc 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).mp hpow).const_mul _
  have hle : ∀ᵐ t ∂volume.restrict (Ioc 0 δ),
      (∑' n : ℤ, ‖row h t n‖ ^ 2) / h ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine (normalized_row_energy_le hh ht.1).trans_eq ?_
    dsimp [g]
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.2 ht.1).ne']
  have hi : IntegrableOn (fun t : ℝ => (∑' n : ℤ, ‖row h t n‖ ^ 2) / h) (Ioc 0 δ) :=
    hg.mono' (measurable_row_energy h).aestronglyMeasurable (hle.mono fun t ht => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (tsum_nonneg fun _ => sq_nonneg _) hh.le)])
  refine ⟨hi, (integral_mono_ae hi hg hle).trans_eq ?_⟩
  rw [← intervalIntegral.integral_of_le hδ]
  dsimp [g]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_zero]
  ring

/-- The cell extension uses the intervals of length (h) centered at
the sites (x + nh). The division by (h) converts lattice mass to density. -/
noncomputable def cellRow (h t x y : ℝ) : ℂ :=
  row h t ⌊(y - x) / h + 1 / 2⌋ / (h : ℂ)

private theorem cell_preimage {h : ℝ} (hh : 0 < h) (x : ℝ) (n : ℤ) :
    (fun y : ℝ => ⌊(y - x) / h + 1 / 2⌋) ⁻¹' {n} =
      Ico (x + ((n : ℝ) - 1 / 2) * h) (x + ((n : ℝ) + 1 / 2) * h) := by
  ext y
  simp only [mem_preimage, mem_singleton_iff, Int.floor_eq_iff, mem_Ico]
  constructor <;> rintro ⟨hl, hr⟩
  · constructor
    · have := (le_div_iff₀ hh).mp (show (n : ℝ) - 1 / 2 ≤ (y - x) / h by linarith)
      linarith
    · have := (div_lt_iff₀ hh).mp (show (y - x) / h < (n : ℝ) + 1 / 2 by linarith)
      linarith
  · constructor
    · have := (le_div_iff₀ hh).mpr
        (show ((n : ℝ) - 1 / 2) * h ≤ y - x by linarith)
      linarith
    · have := (div_lt_iff₀ hh).mpr
        (show y - x < ((n : ℝ) + 1 / 2) * h by linarith)
      linarith

private theorem map_cellIndex {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Measurable (fun y : ℝ => ⌊(y - x) / h + 1 / 2⌋) ∧
      Measure.map (fun y : ℝ => ⌊(y - x) / h + 1 / 2⌋) volume =
        ENNReal.ofReal h • Measure.count := by
  have hm : Measurable (fun y : ℝ => ⌊(y - x) / h + 1 / 2⌋) := by
    apply measurable_to_countable
    intro n
    rw [cell_preimage hh]
    exact measurableSet_Ico
  refine ⟨hm, Measure.ext_of_singleton fun n => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton n), cell_preimage hh,
    Real.volume_Ico, show x + ((n : ℝ) + 1 / 2) * h - (x + ((n : ℝ) - 1 / 2) * h) = h by ring]
  simp

/-- Exact spatial energy of the constant-on-cells extension, independent of the row center. -/
theorem cellRow_integral_sq {h : ℝ} (hh : 0 < h) (t x : ℝ) :
    Integrable (fun y => ‖cellRow h t x y‖ ^ 2) ∧
      (∫ y, ‖cellRow h t x y‖ ^ 2) = (∑' n : ℤ, ‖row h t n‖ ^ 2) / h := by
  let f := fun n : ℤ => ‖row h t n‖ ^ 2 / h ^ 2
  let idx := fun y : ℝ => ⌊(y - x) / h + 1 / 2⌋
  obtain ⟨hm, hmap⟩ := map_cellIndex hh x
  have hmeas : Measurable f := measurable_of_countable f
  have hnonneg (n : ℤ) : 0 ≤ f n := by dsimp [f]; positivity
  let F := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (continuousMultiplier h t)
  have hs : Summable (fun n : ℤ => ‖row h t n‖ ^ 2) := by
    have H := (lp.memℓp (fourierBasis.repr F)).summable (by norm_num)
    have hcoeff (n : ℤ) : fourierCoeff F n = row h t n :=
      fourierCoeff_toLp (continuousMultiplier h t) n
    simpa only [show ENNReal.toReal (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, fourierBasis_repr, hcoeff] using H
  have hf : Integrable f Measure.count := by
    rw [integrable_count_iff]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hs.div_const (h ^ 2)
  have hfm : Integrable f (Measure.map idx volume) := by
    rw [show Measure.map idx volume = ENNReal.ofReal h • Measure.count from hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have heq (y : ℝ) : ‖cellRow h t x y‖ ^ 2 = f (idx y) := by
    simp [cellRow, f, idx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, div_pow]
  simp_rw [heq]
  refine ⟨hfm.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hmeas.aestronglyMeasurable,
    show Measure.map idx volume = ENNReal.ofReal h • Measure.count from hmap,
    integral_smul_measure, ENNReal.toReal_ofReal hh.le, integral_countable' hf]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  dsimp [f]
  rw [tsum_div_const]
  field_simp [hh.ne']

/-- Uniform (O(sqrt{delta})) recent-lag energy for the spatial cell row. -/
theorem cellRow_recent_energy {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (x : ℝ) :
    IntegrableOn (fun t => ∫ y, ‖cellRow h t x y‖ ^ 2) (Ioc 0 δ) ∧
      (∫ t in Ioc 0 δ, ∫ y, ‖cellRow h t x y‖ ^ 2) ≤
        Real.sqrt Real.pi / 2 * Real.sqrt δ := by
  simp_rw [(cellRow_integral_sq hh _ x).2]
  exact normalized_recent_row_energy hh hδ

private theorem fourier_comp_neg (n : ℤ) (u : AddCircle (1 : ℝ)) :
    fourier n (-u) = conj (fourier n u) := by
  rw [← fourier_neg]
  simp only [fourier_apply, zsmul_neg, neg_smul]

/-- Symmetry of the real multiplier implies that the heat coefficients are real. -/
theorem row_im_eq_zero (h t : ℝ) (n : ℤ) : (row h t n).im = 0 := by
  have hm (u : AddCircle (1 : ℝ)) : multiplier h t (-u) = multiplier h t u := by
    simp only [multiplier, fourier_comp_neg, Complex.conj_re]
  let f := fun u : AddCircle (1 : ℝ) => fourier (-n) u * multiplier h t u
  have hf (u : AddCircle (1 : ℝ)) : conj (f u) = f (-u) := by
    simp only [f, map_mul, fourier_comp_neg, hm]
    rw [show conj (multiplier h t u) = multiplier h t u from Complex.conj_ofReal _]
  have hconj : conj (row h t n) = row h t n := by
    change conj (∫ u, f u ∂haarAddCircle) = ∫ u, f u ∂haarAddCircle
    rw [← integral_conj]
    simp_rw [hf]
    exact integral_neg_eq_self f haarAddCircle
  have hi := congrArg Complex.im hconj
  rw [Complex.conj_im] at hi
  linarith

/-- The real-valued spatial row acting on real lattice data and Walsh noise. -/
noncomputable def realCellRow (h t x y : ℝ) : ℝ := (cellRow h t x y).re

private theorem realCellRow_sq (h t x y : ℝ) :
    realCellRow h t x y ^ 2 = ‖cellRow h t x y‖ ^ 2 := by
  let n : ℤ := ⌊(y - x) / h + 1 / 2⌋
  have hreal : ((row h t n).re : ℂ) = row h t n :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, row_im_eq_zero])
  have heq : cellRow h t x y = (((row h t n).re / h : ℝ) : ℂ) := by
    change row h t n / (h : ℂ) = _
    rw [Complex.ofReal_div, hreal]
  rw [realCellRow, heq, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Spatial and recent-lag energy of the real-valued row used in real stochastic convolutions. -/
theorem realCellRow_integral_sq {h : ℝ} (hh : 0 < h) (t x : ℝ) :
    Integrable (fun y => realCellRow h t x y ^ 2) ∧
      (∫ y, realCellRow h t x y ^ 2) = (∑' n : ℤ, ‖row h t n‖ ^ 2) / h := by
  simp_rw [realCellRow_sq]
  exact cellRow_integral_sq hh t x

/-- Uniform recent-lag bound in the real row convention. -/
theorem realCellRow_recent_energy {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (x : ℝ) :
    IntegrableOn (fun t => ∫ y, realCellRow h t x y ^ 2) (Ioc 0 δ) ∧
      (∫ t in Ioc 0 δ, ∫ y, realCellRow h t x y ^ 2) ≤
        Real.sqrt Real.pi / 2 * Real.sqrt δ := by
  simp_rw [realCellRow_sq]
  exact cellRow_recent_energy hh hδ x

/-- Joint measurability in the lag and integration coordinate, for each row center. -/
theorem measurable_realCellRow {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Measurable (fun z : ℝ × ℝ => realCellRow h z.1 x z.2) := by
  have hm : Measurable (fun z : ℝ × ℤ => row h z.1 z.2) := by
    apply measurable_from_prod_countable_left
    intro n
    have hc : Continuous (fun z : ℝ × AddCircle (1 : ℝ) =>
        fourier (-n) z.2 * multiplier h z.1 z.2) :=
      ((fourier (T := 1) (-n)).continuous.comp continuous_snd).mul (continuous_multiplier_prod h)
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  have hi := (map_cellIndex hh x).1
  exact Complex.continuous_re.measurable.comp
    ((hm.comp (measurable_fst.prodMk (hi.comp measurable_snd))).div_const (h : ℂ))

/-- Recent energy on the lag-space product measure, ready for a time-lag change of variables. -/
theorem realCellRow_recent_product_energy {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (x : ℝ) :
    let μ := (volume.restrict (Ioc 0 δ)).prod (volume : Measure ℝ)
    Integrable (fun z : ℝ × ℝ => realCellRow h z.1 x z.2 ^ 2) μ ∧
      (∫ z, realCellRow h z.1 x z.2 ^ 2 ∂μ) ≤ Real.sqrt Real.pi / 2 * Real.sqrt δ := by
  dsimp only
  have hrec := realCellRow_recent_energy hh hδ x
  let f := fun z : ℝ × ℝ => realCellRow h z.1 x z.2 ^ 2
  have hm : Measurable f := (measurable_realCellRow hh x).pow_const 2
  have hi : Integrable f ((volume.restrict (Ioc 0 δ)).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun t => (realCellRow_integral_sq hh t x).1, ?_⟩
    have hnorm (z : ℝ × ℝ) : ‖f z‖ = f z :=
      Real.norm_of_nonneg (sq_nonneg (realCellRow h z.1 x z.2))
    simp_rw [hnorm]
    exact hrec.1
  exact ⟨hi, (integral_prod f hi).trans_le hrec.2⟩

end SBM.SelectionLatticeHeatEnergy
