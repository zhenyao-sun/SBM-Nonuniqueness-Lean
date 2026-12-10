import SBM.SelectionLatticeCenteredRows
import SBM.SelectionHeatKernelGain
import SBM.SelectionLatticeWholeComparison

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionLatticeMild

open SBM.SelectionWalshKernelStability SBM.SelectionHeatKernelGain
open SBM.SelectionLatticeWalshCells SBM.SelectionLatticeMildKernel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

theorem measurable_centeredRow {h : ℝ} (hh : 0 < h) (t x : ℝ) :
    Measurable (centeredRow h t x) :=
  (measurable_dampedRow hh 0 (cellIndex h x)).comp
    (show Measurable (fun p : SpaceTime => (t, p)) from measurable_const.prodMk measurable_id)

theorem centeredRow_support {h t x : ℝ} {p : SpaceTime} (hp : p.1 ∉ Icc 0 t) :
    centeredRow h t x p = 0 := by
  have hn : ¬ (0 < p.1 ∧ p.1 < t) := fun hc => hp ⟨hc.1.le, hc.2.le⟩
  simp [centeredRow, dampedRow, hn]

/-- The whole-lattice mild solution already is the kernel mild solution
for the row of its cell extension and the original Walsh noise. -/
noncomputable def IsLatticeMild.kernelMild {η h T : ℝ} (hh : 0 < h)
    {f : ℤ → ℝ} {b u : Field Ω} (hu : IsLatticeMild W h (regularizedCoeff η) f b u)
    {B : ℝ} (hf : ∀ j, |f j| ≤ B) :
    KernelMild W η u (fun t : Icc (0 : ℝ) T => centeredRow h t) := by
  classical
  let I : Field Ω := fun _ t x => initialFlow h f t (cellIndex h x)
  let S : Field Ω := fun ω t x => sourceFlow h b ω t (cellIndex h x)
  let Z : PredictableL2 F := ⟨0, measurable_const, MemLp.zero⟩
  let G (t : Icc (0 : ℝ) T) (x : ℝ) : PredictableL2 F :=
    if ht : 0 < (t : ℝ) then (hu.2.2.2.2 t ht x).choose else Z
  have hZ : W.walshIntegral.integral Z = 0 := by
    simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 Z Z Z
      (ae_of_all _ fun _ => by simp [Z])
  refine ⟨I, S, G, ?_, ?_⟩
  · intro t x
    by_cases ht : 0 < (t : ℝ)
    · exact ae_of_all _ fun p => by
        simpa only [G, dif_pos ht, centeredRow] using ((hu.2.2.2.2 t ht x).choose_spec).1 p
    · have ht₀ : (t : ℝ) = 0 := le_antisymm (not_lt.mp ht) t.property.1
      exact ae_of_all _ fun p => by
        have hn : ¬(0 < p.2.1 ∧ p.2.1 < (t : ℝ)) := by rw [ht₀]; exact fun h => h.1.not_gt h.2
        simp [G, ht, Z, centeredRow, dampedRow, hn]
  · intro t x
    by_cases ht : 0 < (t : ℝ)
    · simpa only [I, S, G, dif_pos ht] using ((hu.2.2.2.2 t ht x).choose_spec).2
    · have ht₀ : (t : ℝ) = 0 := le_antisymm (not_lt.mp ht) t.property.1
      rw [show G t x = Z from dif_neg ht, hZ]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
      have hSource : S ω t x = 0 := by
        unfold S sourceFlow
        simp only [ht₀, dampedRow]
        have hn (z : SpaceTime) : ¬ (0 < z.1 ∧ z.1 < 0) := fun h => h.1.not_gt h.2
        simp only [hn, if_false, zero_mul, integral_zero]
      rw [hSource]
      simp only [Pi.zero_apply] at hω
      rw [hω, add_zero, add_zero]
      simpa only [I, ht₀, SBM.SelectionLatticeCoordinate.initialFlow_zero hh f hf] using hu.2.2.1 ω x

/-- A common time weight gives any prescribed gain for all sufficiently
fine centered lattice rows. The heat-row gain and uniform square error
are on the same intensity space. -/
theorem exists_eventually_centeredRow_gain {T q : ℝ} (hT : 0 ≤ T) (hq : 0 < q) :
    ∃ a ≥ 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) x,
      Integrable (weightedRow a t (centeredRow h t x)) intensity ∧
      (∫ z, weightedRow a t (centeredRow h t x) z ∂intensity) ≤ q := by
  obtain ⟨a, ha, hFree⟩ := exists_heat_weightedRow_gain (T := T) (q := q / 4) (by positivity)
  obtain ⟨ε, _, hε, hRow⟩ := exists_centeredRow_sq_error hT
  refine ⟨a, ha, ?_⟩
  have hMesh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hMesh, hε.eventually_lt_const (show 0 < q / 4 by positivity)] with h hh hεh
  intro t x
  let k := centeredRow h t x
  let p := convolutionKernel t x
  let e (z : SpaceTime) := (k z - p z) ^ 2
  have hki : Measurable k := measurable_centeredRow hh t x
  obtain ⟨hpi, hpb⟩ := hFree t x
  obtain ⟨hEi, hEb⟩ := hRow h hh t t.property x
  have hDom (z : SpaceTime) : weightedRow a t k z ≤ 2 * weightedRow a t p z + 2 * e z := by
    by_cases hz : (t : ℝ) < z.1
    · have hk₀ : k z = 0 := centeredRow_support fun hz' => hz.not_ge hz'.2
      have hp₀ : p z = 0 := by
        unfold p
        simp [convolutionKernel, show ¬(0 < z.1 ∧ z.1 < (t : ℝ)) from fun h => hz.asymm h.2]
      simp [weightedRow, hk₀, hp₀, e]
    · have hE : Real.exp (a * (z.1 - t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (le_of_not_gt hz)))
      have hA : k z ^ 2 ≤ 2 * p z ^ 2 + 2 * e z := by
        unfold e
        nlinarith [sq_nonneg (k z - 2 * p z)]
      unfold weightedRow
      nlinarith [mul_le_mul_of_nonneg_left hA (Real.exp_pos (a * (z.1 - t))).le,
        mul_le_mul_of_nonneg_right hE (sq_nonneg (k z - p z))]
  have hB : Integrable (fun z => 2 * weightedRow a t p z + 2 * e z) intensity :=
    (hpi.const_mul 2).add (hEi.const_mul 2)
  have hm : Measurable (weightedRow a t k) :=
    ((measurable_fst.sub_const (t : ℝ)).const_mul a).exp.mul (hki.pow_const 2)
  have hI := hB.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (by unfold weightedRow; positivity)]
    exact hDom z)
  refine ⟨hI, (integral_mono hI hB hDom).trans ?_⟩
  have h1 : Integrable (fun z => 2 * weightedRow a t p z) intensity := hpi.const_mul 2
  have h2 : Integrable (fun z => 2 * e z) intensity := hEi.const_mul 2
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  change 2 * (∫ z, weightedRow a t p z ∂intensity) + 2 * (∫ z, e z ∂intensity) ≤ q
  linarith

end SBM.SelectionLatticeMild
