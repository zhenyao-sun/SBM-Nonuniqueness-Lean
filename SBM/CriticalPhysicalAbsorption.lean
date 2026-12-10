import SBM.FrozenParabolicAbsorption
import SBM.CriticalIntervalApproximation
import SBM.IntervalAbsorptionGaussianTail
import SBM.QuadraticAbsorptionGlobal

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- Centering and scaling the lag on a parabolic slab establishes
the physical bounded quadratic absorption equation exactly. -/
theorem quadraticAbsorptionMap_physical_slab
    (f : ℝ → ℝ) (V : ℝ × ℝ → ℝ) {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (x y : ℝ) :
    quadraticAbsorptionMap (fun z => f ((z - x) / Real.sqrt m) / m)
      (fun p => V (p.1 / m, (p.2 - x) / Real.sqrt m) / m) 0 s y =
      quadraticAbsorptionMap f V 0 (s / m) ((y - x) / Real.sqrt m) / m := by
  let d := (Real.sqrt m)⁻¹
  have hd : 0 < d := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have hd2 : d ^ 2 = m⁻¹ := by unfold d; rw [inv_pow, Real.sq_sqrt hm.le]
  have h := quadraticAbsorptionMap_translate (fun z => d ^ 2 * f (d * z))
    (fun p => d ^ 2 * V (d ^ 2 * p.1, d * p.2)) (-x) hs y
  rw [quadraticAbsorptionMap_parabolic_scale f V hd hs] at h
  simpa only [hd2, d, div_eq_inv_mul, neg_add_eq_sub] using h

/-- A smooth normalized terminal datum gives a smooth physical datum
with the correct amplitude and mass on the spatially dilated slab. -/
theorem physical_absorption_datum
    {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hfC : HasCompactSupport f)
    {m q : ℝ} (hm : 0 < m) (hB : ∀ y, f y ∈ Icc 0 q) (hI : (∫ y, f y) ≤ 2 * q) (x : ℝ) :
    let g (y : ℝ) := f ((y - x) / Real.sqrt m) / m
    ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      (∀ y, g y ∈ Icc 0 (q / m)) ∧ (∫ y, g y) ≤ 2 * q / Real.sqrt m := by
  intro g
  let d := (Real.sqrt m)⁻¹
  have hd : 0 < d := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    (hf.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _
  obtain ⟨R, hR⟩ := hfC.exists_pos_le_norm
  have hcompact : HasCompactSupport g := by
    let C := Icc (x - Real.sqrt m * R) (x + Real.sqrt m * R)
    apply HasCompactSupport.intro' (K := C) isCompact_Icc isClosed_Icc
    intro y hy
    have hs : R ≤ |(y - x) / Real.sqrt m| := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hm)]
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hm)).mpr
      by_contra! hh
      have hh' := abs_lt.mp hh
      apply hy
      exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
    change f ((y - x) / Real.sqrt m) / m = 0
    rw [hR.2 _ (by simpa only [Real.norm_eq_abs] using hs), zero_div]
  have hMass : (∫ y, g y) = (∫ y, f y) / Real.sqrt m := by
    have hTrans :
        (∫ y, f ((y - x) / Real.sqrt m)) = ∫ y, f (y / Real.sqrt m) := by
      simpa only [sub_eq_neg_add] using
        (integral_add_left_eq_self (μ := volume) (fun y => f (y / Real.sqrt m)) (-x))
    change (∫ y, f ((y - x) / Real.sqrt m) / m) = _
    rw [integral_div, hTrans]
    simp_rw [div_eq_inv_mul]
    rw [Measure.integral_comp_mul_left f d, abs_of_pos (inv_pos.mpr hd), smul_eq_mul,
      inv_inv, ← mul_assoc]
    have hC : m⁻¹ * Real.sqrt m = (Real.sqrt m)⁻¹ := by
      field_simp [hm.ne', (Real.sqrt_pos.mpr hm).ne']
      exact Real.sq_sqrt hm.le
    rw [hC]
  exact ⟨hg, hcompact, fun y => ⟨div_nonneg (hB _).1 hm.le, div_le_div_of_nonneg_right (hB _).2 hm.le⟩,
    hMass.trans_le (div_le_div_of_nonneg_right hI (Real.sqrt_nonneg _))⟩

/-- The centered physical interval datum is the parabolically dilated
unit interval datum. -/
theorem physical_interval_datum_eq {m : ℝ} (hm : 0 < m) (q x : ℝ) :
    (fun y => (Icc (-1 : ℝ) 1).indicator (fun _ => q) ((y - x) / Real.sqrt m) / m) =
      (Icc (x - Real.sqrt m) (x + Real.sqrt m)).indicator (fun _ => q / m) := by
  funext y
  have hp : (y - x) / Real.sqrt m ∈ Icc (-1 : ℝ) 1 ↔
      y ∈ Icc (x - Real.sqrt m) (x + Real.sqrt m) := by
    simp only [mem_Icc, le_div_iff₀ (Real.sqrt_pos.mpr hm), div_le_iff₀ (Real.sqrt_pos.mpr hm),
      neg_one_mul, one_mul]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  by_cases hy : y ∈ Icc (x - Real.sqrt m) (x + Real.sqrt m)
  · rw [indicator_of_mem (hp.mpr hy), indicator_of_mem hy]
  · rw [indicator_of_notMem (fun h => hy (hp.mp h)), indicator_of_notMem hy, zero_div]

/-- The actual centered physical absorption potential has the uniform
Gaussian envelope on the parabolically scaled late slab. -/
theorem exists_physical_interval_absorption
    {m q : ℝ} (hm : 0 < m) (hq : 0 < q) (x : ℝ) :
    let χ := (Icc (x - Real.sqrt m) (x + Real.sqrt m)).indicator (fun _ => q / m)
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧
      (∀ p ∈ Ici 0 ×ˢ (univ : Set ℝ), G p ∈ Icc 0 (q / m) ∧
        G p = quadraticAbsorptionMap χ G 0 p.1 p.2) ∧
      ∀ s ∈ Icc (m / 2) m, ∀ y,
        G (s, y) ≤ ((2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) / m) *
          Real.exp (-(3 / 16 : ℝ) * ((y - x) / Real.sqrt m) ^ 2) := by
  intro χ
  let f := (Icc (-1 : ℝ) 1).indicator (fun _ => q)
  have hf : Measurable f := measurable_const.indicator measurableSet_Icc
  have hfB (y : ℝ) : f y ∈ Icc 0 q := by
    by_cases h : y ∈ Icc (-1 : ℝ) 1 <;> simp [f, h, hq.le]
  obtain ⟨V, hVm, hV⟩ := exists_quadraticAbsorption_nonneg_global (a := 0) hf hfB
  let G (p : ℝ × ℝ) := V (p.1 / m, (p.2 - x) / Real.sqrt m) / m
  have hGm : Measurable G :=
    (hVm.comp ((measurable_fst.div_const m).prodMk ((measurable_snd.sub_const x).div_const _))).div_const m
  refine ⟨G, hGm, ?_, ?_⟩
  · intro p hp
    have hv := hV (p.1 / m, (p.2 - x) / Real.sqrt m)
      ⟨div_nonneg hp.1 hm.le, mem_univ _⟩
    refine ⟨⟨div_nonneg hv.1.1 hm.le, div_le_div_of_nonneg_right hv.1.2 hm.le⟩, ?_⟩
    dsimp only [χ]
    rw [← physical_interval_datum_eq hm q x, quadraticAbsorptionMap_physical_slab f V hm hp.1 x p.2]
    exact congrArg (fun r => r / m) hv.2
  · intro s hs y
    have hs' : s / m ∈ Icc (1 / 2 : ℝ) 1 := by
      constructor
      · exact (le_div_iff₀ hm).mpr (by linarith [hs.1])
      · exact (div_le_one hm).mpr hs.2
    have hv := quadraticAbsorption_indicator_gaussian_tail hq zero_le_one hVm
      (fun p hp => hV p ⟨hp.1.1, hp.2⟩) hs' hs'.2 ((y - x) / Real.sqrt m)
    change _ / m ≤ _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hv hm.le

private theorem ae_ne_physical_endpoints {m : ℝ} (hm : 0 < m) (x : ℝ) :
    ∀ᵐ y : ℝ ∂volume, |(y - x) / Real.sqrt m| ≠ 1 := by
  have hne (a : ℝ) : ∀ᵐ y ∂volume, y ≠ a := by
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton a : volume ({a} : Set ℝ) = 0)
  filter_upwards [hne (x + Real.sqrt m), hne (x - Real.sqrt m)] with y h₁ h₂ he
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hm), div_eq_iff (Real.sqrt_pos.mpr hm).ne', one_mul] at he
  rcases le_or_gt 0 (y - x) with h | h
  · rw [abs_of_nonneg h] at he
    exact h₁ (by linarith)
  · rw [abs_of_neg h] at he
    exact h₂ (by linarith)

/-- The smooth approximation to the centered physical interval datum
keeps the scaled total mass, amplitude and almost-everywhere limit. -/
theorem exists_physical_interval_smooth_tests {m q : ℝ} (hm : 0 < m) (hq : 0 < q) (x : ℝ) :
    let χ := (Icc (x - Real.sqrt m) (x + Real.sqrt m)).indicator (fun _ => q / m)
    ∃ ρ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (ρ n) ∧ HasCompactSupport (ρ n) ∧
        (∀ y, 0 ≤ ρ n y ∧ ρ n y ≤ χ y) ∧ (∫ y, ρ n y) ≤ 2 * q / Real.sqrt m) ∧
      (∀ᵐ y : ℝ ∂volume, Tendsto (fun n => ρ n y) atTop (𝓝 (χ y))) := by
  intro χ
  obtain ⟨ρ, hρ, hρlim⟩ := exists_critical_interval_smoothTests
  let f (n : ℕ) (y : ℝ) := q * ρ n y
  let g (n : ℕ) (y : ℝ) := f n ((y - x) / Real.sqrt m) / m
  let J := Icc (-1 : ℝ) 1
  let χ₀ := J.indicator (fun _ => q)
  have hEq : (fun y => χ₀ ((y - x) / Real.sqrt m) / m) = χ := physical_interval_datum_eq hm q x
  have hχI : Integrable χ₀ :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C := q) measure_Icc_lt_top.ne)
  have hF (n : ℕ) (y : ℝ) : 0 ≤ f n y ∧ f n y ≤ χ₀ y := by
    refine ⟨mul_nonneg hq.le ((hρ n).2 y).1, ?_⟩
    have h := mul_le_mul_of_nonneg_left ((hρ n).2 y).2 hq.le
    by_cases hy : y ∈ J <;> simpa [χ₀, J, hy] using h
  have hA (n : ℕ) (y : ℝ) : f n y ∈ Icc 0 q := by
    refine ⟨(hF n y).1, (hF n y).2.trans ?_⟩
    by_cases hy : y ∈ J <;> simp [χ₀, hy, hq.le]
  have hSm (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (f n) := ContDiff.mul contDiff_const (hρ n).1
  have hC (n : ℕ) : HasCompactSupport (f n) := by
    apply HasCompactSupport.intro' (K := J) isCompact_Icc isClosed_Icc
    intro y hy
    exact le_antisymm ((hF n y).2.trans_eq (indicator_of_notMem hy _)) (hF n y).1
  have hM (n : ℕ) : (∫ y, f n y) ≤ 2 * q := by
    have hb := integral_mono ((hSm n).continuous.integrable_of_hasCompactSupport (hC n))
      hχI (fun y => (hF n y).2)
    refine hb.trans_eq ?_
    rw [show χ₀ = J.indicator (fun _ => q) from rfl, integral_indicator measurableSet_Icc,
      setIntegral_const]
    norm_num [measureReal_def, Real.volume_Icc, mul_comm]
  refine ⟨g, ?_, ?_⟩
  · intro n
    obtain ⟨hg, hc, _, hi⟩ := physical_absorption_datum (hSm n) (hC n) hm (hA n) (hM n) x
    refine ⟨hg, hc, fun y => ⟨div_nonneg (hF n _).1 hm.le, ?_⟩, hi⟩
    exact (div_le_div_of_nonneg_right (hF n _).2 hm.le).trans_eq (congrFun hEq y)
  · filter_upwards [ae_ne_physical_endpoints hm x] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hρlim ((y - x) / Real.sqrt m) hy] with n hn
    rw [← hEq]
    change χ₀ ((y - x) / Real.sqrt m) / m = q * ρ n ((y - x) / Real.sqrt m) / m
    rw [hn]
    by_cases hy' : (y - x) / Real.sqrt m ∈ J <;> simp [χ₀, J, hy']


end SBM
