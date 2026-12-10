import SBM.SelectionLatticeForcingError
import SBM.HeatKernelSpatialVariation
import SBM.ConvolutionSpatialBound

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionLatticeMild

open SBM.SelectionLatticeMildKernel SBM.SelectionLatticeHeatConvergence
open SBM.SelectionLatticeWalshCells

/-- The physical site of the cell containing the observation. -/
noncomputable def cellCenter (h x : ℝ) : ℝ := h * (cellIndex h x : ℝ)

theorem abs_cellCenter_sub_le {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |cellCenter h x - x| ≤ h / 2 := by
  have hx := (mem_cell_iff_index hh (cellIndex h x) x).mpr rfl
  change ((cellIndex h x : ℝ) - 1 / 2) * h ≤ x ∧
    x < ((cellIndex h x : ℝ) + 1 / 2) * h at hx
  rw [abs_le]
  unfold cellCenter
  constructor <;> linarith [hx.1, hx.2.le]

/-- The lattice mild row for the field extended constantly over each cell. -/
noncomputable def centeredRow (h t x : ℝ) : SpaceTime → ℝ :=
  dampedRow h 0 t (cellIndex h x)

theorem centeredRow_eq {h : ℝ} (hh : 0 < h) (t x : ℝ) :
    centeredRow h t x = latticeConvolutionKernel h t (cellCenter h x) :=
  funext (dampedRow_zero_eq_latticeConvolutionKernel hh t (cellIndex h x))

/-- The exact cell-extended mild rows have a common vanishing
space-time square-error budget to the continuum rows. -/
theorem exists_centeredRow_sq_error {T : ℝ} (hT : 0 ≤ T) :
    ∃ ε : ℝ → ℝ, (∀ h, 0 ≤ ε h) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ h > 0, ∀ t ∈ Icc 0 T, ∀ x,
        Integrable (fun p => (centeredRow h t x p - convolutionKernel t x p) ^ 2) intensity ∧
        (∫ p, (centeredRow h t x p - convolutionKernel t x p) ^ 2 ∂intensity) ≤ ε h := by
  obtain ⟨ε, hε₀, hε, hRow⟩ := latticeConvolutionKernel_uniform_error hT
  let F (h : ℝ) := 2 * ε h + 2 * |h| / Real.sqrt Real.pi
  have hF₀ (h : ℝ) : 0 ≤ F h :=
    add_nonneg (mul_nonneg (by norm_num) (hε₀ h)) (by positivity)
  have hLim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [F, mul_zero, abs_zero, zero_div, add_zero] using
      (hε.const_mul (2 : ℝ)).add ((hid.abs.const_mul (2 : ℝ)).div_const (Real.sqrt Real.pi))
  refine ⟨F, hF₀, hLim, ?_⟩
  intro h hh t ht x
  let y := cellCenter h x
  let k := latticeConvolutionKernel h t y
  let p := convolutionKernel t y
  let q := convolutionKernel t x
  obtain ⟨hk, hke⟩ := hRow h hh t ht y
  have hp := integrable_sq_sub_convolutionKernel ht.1 ht.1 y x
  have hq (v : SpaceTime) : (k v - q v) ^ 2 ≤ 2 * (k v - p v) ^ 2 + 2 * (p v - q v) ^ 2 := by
    nlinarith [sq_nonneg (k v - p v - (p v - q v))]
  have hki : Integrable (fun v => (k v - q v) ^ 2) intensity := by
    refine ((hk.const_mul 2).add (hp.const_mul 2)).mono' ?_ (ae_of_all _ fun v => ?_)
    · exact (((measurable_latticeConvolutionKernel hh t y).sub
        (measurable_convolutionKernel t x)).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hq v
  have hSum := integral_mono hki ((hk.const_mul 2).add (hp.const_mul 2)) hq
  have hp' : (∫ p', (p p' - q p') ^ 2 ∂intensity) ≤ h / Real.sqrt Real.pi := by
    refine (integral_sq_sub_convolutionKernel_space_le ht.1 y x).trans ?_
    have h := abs_cellCenter_sub_le hh x
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  rw [centeredRow_eq hh]
  refine ⟨hki, hSum.trans ?_⟩
  have hk' : Integrable (fun v => 2 * (k v - p v) ^ 2) intensity := hk.const_mul 2
  have hpp : Integrable (fun v => 2 * (p v - q v) ^ 2) intensity := hp.const_mul 2
  change (∫ v, 2 * (k v - p v) ^ 2 + 2 * (p v - q v) ^ 2 ∂intensity) ≤ F h
  change _ ≤ 2 * ε h + 2 * |h| / Real.sqrt Real.pi
  rw [integral_add hk' hpp, integral_const_mul, integral_const_mul, abs_of_pos hh]
  exact add_le_add (mul_le_mul_of_nonneg_left hke (by norm_num))
    ((mul_le_mul_of_nonneg_left hp' (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_div_assoc _ _ _).symm)

private theorem abs_driftConvolution_sub_space_le {t : ℝ} (ht : 0 ≤ t) (x y : ℝ)
    {b : Field Ω} {ω : Ω} (hbm : Measurable (fun p : SpaceTime => b ω p.1 p.2))
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ r z, |b ω r z| ≤ B) :
    |driftConvolution b ω t x - driftConvolution b ω t y| ≤
      B * (|x - y| * (2 * Real.sqrt 2 * Real.sqrt t)) := by
  let v (p : SpaceTime) := b ω p.1 p.2
  let k (a : ℝ) := convolutionKernel t a
  have hv (a : ℝ) : Integrable (fun p => k a p * v p) intensity := by
    refine ((integrable_convolutionKernel t a).norm.const_mul B).mono'
      (((measurable_convolutionKernel t a).mul hbm).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
      rw [norm_mul, Real.norm_eq_abs (v p), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB p.1 p.2) (norm_nonneg (k a p))
  have hi : Integrable (fun p => |k x p - k y p|) intensity :=
    ((integrable_convolutionKernel t x).sub (integrable_convolutionKernel t y)).abs
  change |(∫ p, k x p * v p ∂intensity) - ∫ p, k y p * v p ∂intensity| ≤ _
  rw [← integral_sub (hv x) (hv y)]
  simp_rw [← sub_mul]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono_of_nonneg
    (f := fun p => |(k x p - k y p) * v p|) (g := fun p => B * |k x p - k y p|)
    (ae_of_all _ fun p => abs_nonneg _) (hi.const_mul B)
    (ae_of_all _ fun p => by
      change |(k x p - k y p) * v p| ≤ B * |k x p - k y p|
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB p.1 p.2) (abs_nonneg _))
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (integral_abs_sub_convolutionKernel_shift_le ht x y) hB₀)

/-- A single vanishing source error controls the cell-extended
regularized lattice at every observation, even between lattice sites. -/
theorem exists_cell_sourceFlow_error (T : ℝ) :
    ∃ ε : ℝ → ℝ, (∀ h, 0 ≤ ε h) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ h > 0, ∀ t ∈ Icc 0 T, ∀ x, ∀ b : Field Ω, ∀ ω : Ω,
        Measurable (fun p : SpaceTime => b ω p.1 p.2) →
        ∀ B : ℝ, 0 ≤ B → (∀ r y, |b ω r y| ≤ B) →
          |sourceFlow h b ω t (cellIndex h x) - driftConvolution b ω t x| ≤ B * ε h := by
  obtain ⟨ε, hε₀, hε, hE⟩ := exists_sourceFlow_error (Ω := Ω) T
  let G (h : ℝ) := ε h + |h| * (Real.sqrt 2 * Real.sqrt T)
  have hG₀ (h : ℝ) : 0 ≤ G h := add_nonneg (hε₀ h) (by positivity)
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hGLim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    simpa only [G, abs_zero, zero_mul, add_zero] using
      hε.add (hid.abs.mul_const (Real.sqrt 2 * Real.sqrt T))
  refine ⟨G, hG₀, hGLim, ?_⟩
  intro h hh t ht x b ω hm B hB₀ hB
  let y := cellCenter h x
  have hNear := abs_cellCenter_sub_le hh x
  have hK : |y - x| * (2 * Real.sqrt 2 * Real.sqrt t) ≤
      |h| * (Real.sqrt 2 * Real.sqrt T) := by
    rw [abs_of_pos hh]
    calc
      _ ≤ (h / 2) * (2 * Real.sqrt 2 * Real.sqrt T) :=
        mul_le_mul hNear (by gcongr; exact ht.2) (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ |sourceFlow h b ω t (cellIndex h x) - driftConvolution b ω t y| +
        |driftConvolution b ω t y - driftConvolution b ω t x| :=
      abs_sub_le _ _ _
    _ ≤ B * ε h + B * (|h| * (Real.sqrt 2 * Real.sqrt T)) :=
      add_le_add (hE h hh t ht (cellIndex h x) b ω hm B hB₀ hB)
        ((abs_driftConvolution_sub_space_le ht.1 y x hm hB₀ hB).trans
          (mul_le_mul_of_nonneg_left hK hB₀))
    _ = _ := by unfold G; ring

end SBM.SelectionLatticeMild
