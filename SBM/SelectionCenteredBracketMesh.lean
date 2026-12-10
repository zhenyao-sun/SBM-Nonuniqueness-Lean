import SBM.SelectionSignedMeshEnergy
import SBM.SelectionSignedProductLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

namespace SBM.SelectionCenteredBracketMesh

open SBM.SelectionSignedMeshEnergy SBM.SelectionSignedProductLimit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P]

private theorem memLp_two_of_abs_le {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, |f ω| ≤ C) : MemLp f 2 P :=
  (memLp_const C).mono' hf.aestronglyMeasurable (hC.mono fun _ h =>
    (Real.norm_eq_abs _).trans_le h)

/-- The squared (L²) norm of a sum of centered adapted increments is
the sum of their squared norms. The filtration index refers to the
left endpoint, and the increment itself is measurable at the right. -/
theorem integral_sq_sum_centered (F : Filtration ℕ mΩ) {Z : ℕ → Ω → ℝ} {l : ℕ}
    (hZ : ∀ i < l, StronglyMeasurable[F (i + 1)] (Z i))
    (hZi : ∀ i < l, MemLp (Z i) 2 P)
    (hc : ∀ i < l, P[Z i | F i] =ᵐ[P] 0) :
    (∫ ω, (∑ i ∈ range l, Z i ω) ^ 2 ∂P) =
      ∑ i ∈ range l, ∫ ω, Z i ω ^ 2 ∂P := by
  induction l with
  | zero => simp
  | succ l ih =>
    let S (ω : Ω) := ∑ i ∈ range l, Z i ω
    have hSL : MemLp S 2 P :=
      memLp_finset_sum _ fun i hi => hZi i ((mem_range.mp hi).trans (Nat.lt_succ_self _))
    have hSm : StronglyMeasurable[F l] S := by
      exact (Finset.measurable_sum _ fun i hi =>
        (hZ i ((mem_range.mp hi).trans (Nat.lt_succ_self _))).measurable.mono
          (F.mono (mem_range.mp hi)) le_rfl).stronglyMeasurable
    have hzL := hZi l (Nat.lt_succ_self _)
    have hzint : Integrable (Z l) P := hzL.integrable (by norm_num)
    have hi : Integrable (S * Z l) P := hSL.integrable_mul hzL
    have hzero : (∫ ω, (S * Z l) ω ∂P) = 0 := by
      rw [← integral_condExp (F.le l)]
      have he := condExp_mul_of_stronglyMeasurable_left hSm hi hzint
      have he' : P[S * Z l | F l] =ᵐ[P] (0 : Ω → ℝ) := by
        filter_upwards [he, hc l (Nat.lt_succ_self _)] with ω h hw
        simp only [h, Pi.mul_apply, hw, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae he']
      simp
    have hS₂ := (memLp_two_iff_integrable_sq hSL.1).1 hSL
    have hZ₂ := (memLp_two_iff_integrable_sq hzL.1).1 hzL
    simp_rw [sum_range_succ]
    have hsq (ω : Ω) : (S ω + Z l ω) ^ 2 =
        S ω ^ 2 + (2 * (S * Z l) ω) + Z l ω ^ 2 := by simp only [Pi.mul_apply]; ring
    change (∫ ω, (S ω + Z l ω) ^ 2 ∂P) = _
    simp_rw [hsq]
    have hadd := integral_add (hS₂.add (hi.const_mul 2)) hZ₂
    simp only [Pi.add_apply] at hadd
    rw [hadd, integral_add hS₂ (hi.const_mul 2),
      integral_const_mul, hzero, mul_zero, add_zero,
      ih (fun i hi => hZ i (hi.trans (Nat.lt_succ_self _)))
        (fun i hi => hZi i (hi.trans (Nat.lt_succ_self _)))
        (fun i hi => hc i (hi.trans (Nat.lt_succ_self _)))]

/-- A quantitative estimate for weighted compensated cross terms. Taking
`N = M` and `C` equal to the square bracket gives the square case.
The oscillation only needs to bound the increments of the second factor. -/
theorem weighted_centered_cross_sq_le (F : Filtration ℕ mΩ)
    {M N C w : ℕ → Ω → ℝ} {δ : Ω → ℝ} {b : ℕ → ℝ} {l : ℕ} {R W ε D : ℝ}
    (hR : 0 ≤ R) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hδm : Measurable δ) (hδ : ∀ᵐ ω ∂P, δ ω ∈ Icc 0 R)
    (hb : ∀ i < l, b i ∈ Icc 0 ε) (hbudget : ∑ i ∈ range l, b i ≤ D)
    (hm : ∀ i < l, Measurable[F (i + 1)] (M i))
    (hn : ∀ i < l, Measurable[F (i + 1)] (N i))
    (hcm : ∀ i < l, Measurable[F (i + 1)] (C i))
    (hwm : ∀ i < l, Measurable[F i] (w i))
    (hM : ∀ i < l, ∀ᵐ ω ∂P, |M i ω| ≤ R)
    (hN : ∀ i < l, ∀ᵐ ω ∂P, |N i ω| ≤ δ ω)
    (hC : ∀ i < l, ∀ᵐ ω ∂P, |C i ω| ≤ b i)
    (hw : ∀ i < l, ∀ᵐ ω ∂P, |w i ω| ≤ W)
    (hc : ∀ i < l, P[(fun ω => M i ω * N i ω - C i ω) | F i] =ᵐ[P] 0) :
    let S := fun ω => ∑ i ∈ range l, w i ω * (M i ω * N i ω - C i ω)
    MemLp S 2 P ∧
      (∫ ω, S ω ^ 2 ∂P) ≤
        2 * W ^ 2 * ((∫ ω, δ ω ^ 2 * squaredMeshEnergy M l ω ∂P) + ε * D) := by
  intro S
  let V (i : ℕ) (ω : Ω) := M i ω * N i ω - C i ω
  let Z (i : ℕ) (ω : Ω) := w i ω * V i ω
  have hm₀ (i : ℕ) (hi : i < l) := (hm i hi).mono (F.le _) le_rfl
  have hV (i : ℕ) (hi : i < l) : Measurable[F (i + 1)] (V i) :=
    ((hm i hi).mul (hn i hi)).sub (hcm i hi)
  have hZ (i : ℕ) (hi : i < l) : Measurable[F (i + 1)] (Z i) :=
    ((hwm i hi).mono (F.mono (Nat.le_succ _)) le_rfl).mul (hV i hi)
  have hVb (i : ℕ) (hi : i < l) : ∀ᵐ ω ∂P, |V i ω| ≤ R * R + b i := by
    filter_upwards [hM i hi, hN i hi, hC i hi, hδ] with ω hmi hni hci hd
    exact (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul]
      exact mul_le_mul hmi (hni.trans hd.2) (abs_nonneg _) hR) hci)
  have hVi (i : ℕ) (hi : i < l) : Integrable (V i) P :=
    (integrable_const _).mono' ((hV i hi).mono (F.le _) le_rfl).aestronglyMeasurable
      ((hVb i hi).mono fun _ h => (Real.norm_eq_abs _).trans_le h)
  have hZi (i : ℕ) (hi : i < l) : MemLp (Z i) 2 P := by
    apply memLp_two_of_abs_le ((hZ i hi).mono (F.le _) le_rfl)
      (C := W * (R * R + b i))
    filter_upwards [hw i hi, hVb i hi] with ω hwi hvi
    change |w i ω * V i ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul hwi hvi (abs_nonneg _) hW
  have hZc (i : ℕ) (hi : i < l) : P[Z i | F i] =ᵐ[P] 0 := by
    have he := condExp_mul_of_stronglyMeasurable_left (hwm i hi).stronglyMeasurable
      ((hZi i hi).integrable (by norm_num)) (hVi i hi)
    filter_upwards [he, hc i hi] with ω h hw'
    change P[w i * V i | F i] ω = 0
    change P[V i | F i] ω = 0 at hw'
    rw [h, Pi.mul_apply, hw', mul_zero]
  refine ⟨memLp_finset_sum _ fun i hi => hZi i (mem_range.mp hi), ?_⟩
  change (∫ ω, (∑ i ∈ range l, Z i ω) ^ 2 ∂P) ≤ _
  rw [integral_sq_sum_centered F (fun i hi => (hZ i hi).stronglyMeasurable) hZi hZc]
  have hDomi (i : ℕ) (hi : i < l) :
      Integrable (fun ω => δ ω ^ 2 * M i ω ^ 2) P := by
    apply (integrable_const (R ^ 2 * R ^ 2)).mono'
      (((hδm.pow_const 2).mul ((hm₀ i hi).pow_const 2)).aestronglyMeasurable)
    filter_upwards [hδ, hM i hi] with ω hd hm'
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul (pow_le_pow_left₀ hd.1 hd.2 2)
      (by rw [← sq_abs (M i ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hm' 2)
      (sq_nonneg _) (sq_nonneg _)
  have hdiag (i : ℕ) (hi : i < l) : (∫ ω, Z i ω ^ 2 ∂P) ≤
      2 * W ^ 2 * ((∫ ω, δ ω ^ 2 * M i ω ^ 2 ∂P) + ε * b i) := by
    let g (ω : Ω) := 2 * W ^ 2 * (δ ω ^ 2 * M i ω ^ 2 + ε * b i)
    have hgi : Integrable g P := ((hDomi i hi).add (integrable_const _)).const_mul _
    refine (integral_mono_ae ((memLp_two_iff_integrable_sq (hZi i hi).1).1 (hZi i hi)) hgi ?_).trans_eq ?_
    · filter_upwards [hN i hi, hC i hi, hw i hi, hδ] with ω hn' hc' hw' hd
      have hN₂ : N i ω ^ 2 ≤ δ ω ^ 2 := by
        rw [← sq_abs (N i ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hn' 2
      have hC₂ : C i ω ^ 2 ≤ ε * b i := by
        rw [← sq_abs (C i ω)]
        exact (pow_le_pow_left₀ (abs_nonneg _) hc' 2).trans
          (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hb i hi).2 (hb i hi).1)
      have hw₂ : w i ω ^ 2 ≤ W ^ 2 := by
        rw [← sq_abs (w i ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hw' 2
      have hprod : (M i ω * N i ω) ^ 2 ≤ δ ω ^ 2 * M i ω ^ 2 := by
        rw [mul_pow, mul_comm (δ ω ^ 2)]
        exact mul_le_mul_of_nonneg_left hN₂ (sq_nonneg _)
      change (w i ω * (M i ω * N i ω - C i ω)) ^ 2 ≤ g ω
      rw [mul_pow]
      calc
        _ ≤ W ^ 2 * (M i ω * N i ω - C i ω) ^ 2 :=
          mul_le_mul_of_nonneg_right hw₂ (sq_nonneg _)
        _ ≤ W ^ 2 * (2 * ((M i ω * N i ω) ^ 2 + C i ω ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (M i ω * N i ω + C i ω)]) (sq_nonneg _)
        _ ≤ W ^ 2 * (2 * (δ ω ^ 2 * M i ω ^ 2 + ε * b i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hprod hC₂) (by norm_num))
            (sq_nonneg _)
        _ = _ := by dsimp [g]; ring
    · dsimp only [g]
      rw [integral_const_mul, integral_add (hDomi i hi) (integrable_const _)]
      simp
  refine (sum_le_sum fun i hi => hdiag i (mem_range.mp hi)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← integral_finset_sum _ (fun i hi => hDomi i (mem_range.mp hi))]
  simp_rw [← mul_sum, squaredMeshEnergy]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hbudget hε) _) (by positivity)


/-- On localized meshes, compensated square and cross-bracket sums with
bounded predictable weights vanish in mean square and in probability.
Only the first factor needs a square-compensation identity to supply
the uniform mesh-energy bound. -/
theorem weighted_centered_cross_tendsto
    (F : ℕ → Filtration ℕ mΩ) {M N A C w : ℕ → ℕ → Ω → ℝ}
    {δ : ℕ → Ω → ℝ} {b : ℕ → ℕ → ℝ} {l : ℕ → ℕ} {R W D : ℝ} {ε : ℕ → ℝ}
    (hR : 0 ≤ R) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hε : ∀ j, 0 ≤ ε j) (hεlim : Tendsto ε atTop (𝓝 0))
    (hδm : ∀ j, Measurable (δ j)) (hδ : ∀ j, ∀ᵐ ω ∂P, δ j ω ∈ Icc 0 R)
    (hδlim : ∀ᵐ ω ∂P, Tendsto (fun j => δ j ω) atTop (𝓝 0))
    (hb : ∀ j i, i < l j → b j i ∈ Icc 0 (ε j))
    (hbudget : ∀ j, ∑ i ∈ range (l j), b j i ≤ D)
    (hm : ∀ j i, i < l j → Measurable[F j (i + 1)] (M j i))
    (hn : ∀ j i, i < l j → Measurable[F j (i + 1)] (N j i))
    (ha : ∀ j i, i < l j → Measurable (A j i))
    (hcm : ∀ j i, i < l j → Measurable[F j (i + 1)] (C j i))
    (hwm : ∀ j i, i < l j → Measurable[F j i] (w j i))
    (hM : ∀ j i, i < l j → ∀ᵐ ω ∂P, |M j i ω| ≤ R)
    (hN : ∀ j i, i < l j → ∀ᵐ ω ∂P, |N j i ω| ≤ δ j ω)
    (hA : ∀ j i, i < l j → ∀ᵐ ω ∂P, A j i ω ∈ Icc 0 (b j i))
    (hC : ∀ j i, i < l j → ∀ᵐ ω ∂P, |C j i ω| ≤ b j i)
    (hw : ∀ j i, i < l j → ∀ᵐ ω ∂P, |w j i ω| ≤ W)
    (hca : ∀ j i, i < l j → P[(fun ω => M j i ω ^ 2 - A j i ω) | F j i] =ᵐ[P] 0)
    (hc : ∀ j i, i < l j → P[(fun ω => M j i ω * N j i ω - C j i ω) | F j i] =ᵐ[P] 0) :
    let S := fun j ω => ∑ i ∈ range (l j), w j i ω * (M j i ω * N j i ω - C j i ω)
    Tendsto (fun j => ∫ ω, S j ω ^ 2 ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P S atTop 0 := by
  intro S
  let E (j : ℕ) := squaredMeshEnergy (M j) (l j)
  let d (j : ℕ) (ω : Ω) := δ j ω ^ 2
  have hE (j : ℕ) : MemLp (E j) 2 P ∧
      (∫ ω, E j ω ^ 2 ∂P) ≤ (R ^ 2 + 2 * D) * D :=
    squaredMeshEnergy_second_moment_le (F j) hD (fun i hi => (hb j i hi).1)
      (hbudget j) (hm j) (ha j) (hM j) (hA j) (hca j)
  have hdm (j : ℕ) : Measurable (d j) := (hδm j).pow_const 2
  have hd₀ (j : ℕ) : 0 ≤ᵐ[P] d j := ae_of_all _ fun ω => sq_nonneg _
  have hdb (j : ℕ) : ∀ᵐ ω ∂P, |d j ω| ≤ R ^ 2 := (hδ j).mono fun ω hω => by
    dsimp [d]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hω.1 hω.2 2
  have hdlim : ∀ᵐ ω ∂P, Tendsto (fun j => d j ω) atTop (𝓝 0) :=
    hδlim.mono fun ω hω => by simpa [d] using hω.pow 2
  have hd₂ := integral_sq_bounded_oscillation_tendsto_zero
    (fun j => (hdm j).aestronglyMeasurable) hdb hdlim
  have hdl := oscillation_times_energy_tendsto_zero
    (fun j => memLp_two_of_abs_le (hdm j) (hdb j)) (fun j => (hE j).1)
    hd₀ (fun j => ae_of_all _ (squaredMeshEnergy_nonneg (M j) (l j)))
    (fun j => (hE j).2) hd₂
  have hS (j : ℕ) : MemLp (S j) 2 P ∧
      (∫ ω, S j ω ^ 2 ∂P) ≤ 2 * W ^ 2 * ((∫ ω, d j ω * E j ω ∂P) + ε j * D) :=
    weighted_centered_cross_sq_le (F j) hR hW (hε j) (hδm j) (hδ j) (hb j)
      (hbudget j) (hm j) (hn j) (hcm j) (hwm j) (hM j) (hN j) (hC j) (hw j) (hc j)
  have hupper : Tendsto (fun j => 2 * W ^ 2 * ((∫ ω, d j ω * E j ω ∂P) + ε j * D))
      atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero, mul_zero] using
      (hdl.add (hεlim.mul_const D)).const_mul (2 * W ^ 2)
  have hsq : Tendsto (fun j => ∫ ω, S j ω ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => (hS j).2)
  refine ⟨hsq, ?_⟩
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    (fun j => (hS j).1.1) aestronglyMeasurable_zero
  simp only [sub_zero]
  have hnorm (j : ℕ) : eLpNorm (S j) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, S j ω ^ 2 ∂P)) := by
    rw [(hS j).1.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp_rw [hnorm]
  simpa only [Function.comp_apply, Real.sqrt_zero, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)

end SBM.SelectionCenteredBracketMesh
