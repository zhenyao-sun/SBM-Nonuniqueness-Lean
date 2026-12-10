import SBM.Coefficient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Order.Compact

open Filter Function MeasureTheory Set
open scoped Topology BigOperators

namespace SBM.SelectionFiniteComparison

/-- Linearize the exact regularized coefficient at two real field values,
including when the fields meet or are below zero. -/
noncomputable def differenceSlope (η x y : ℝ) : ℝ :=
  (regularizedCoeff η x - regularizedCoeff η y) / (x - y)

theorem differenceSlope_mul (η x y : ℝ) :
    differenceSlope η x y * (x - y) = regularizedCoeff η x - regularizedCoeff η y := by
  unfold differenceSlope
  by_cases h : x = y
  · simp [h]
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem abs_differenceSlope_le {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    |differenceSlope η x y| ≤ (2 * Real.sqrt η)⁻¹ := by
  have hden : 0 < 2 * Real.sqrt η := by positivity
  unfold differenceSlope
  by_cases h : x = y
  · simp [h]
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]
    simpa only [div_eq_mul_inv, mul_comm] using abs_regularizedCoeff_sub_le hη x y

theorem measurable_differenceSlope (η : ℝ) :
    Measurable (fun z : ℝ × ℝ => differenceSlope η z.1 z.2) := by
  have hc : Continuous (regularizedCoeff η) := by
    unfold regularizedCoeff
    exact (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add
      continuous_const)).sub continuous_const
  exact ((hc.measurable.comp measurable_fst).sub (hc.measurable.comp measurable_snd)).div
    (measurable_fst.sub measurable_snd)

/-- Positivity for a finite cooperative Volterra system. The forcing enters
through its nonnegative primitive and may depend on the realized path. -/
theorem finite_cooperative_nonneg {ι : Type*} [Fintype ι] {T K R : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (u f : ℝ → ι → ℝ) (A : ℝ → ι → ι → ℝ)
    (hu : ∀ t ∈ Icc 0 T, ∀ i, |u t i| ≤ R)
    (hf : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ f t i)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j, 0 ≤ A t i j ∧ A t i j ≤ K)
    (hi : ∀ t ∈ Icc 0 T, ∀ i,
      IntegrableOn (fun s => ∑ j, A s i j * u s j) (Ioc 0 t))
    (heq : ∀ t ∈ Icc 0 T, ∀ i,
      u t i = f t i + ∫ s in Ioc 0 t, ∑ j, A s i j * u s j) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ u t i := by
  let B := (Fintype.card ι : ℝ) * K
  let a := B + 1
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hK
  have ha : 0 < a := by dsimp [a]; linarith
  let S : Set ℝ := insert 0 {v | ∃ t ∈ Icc 0 T, ∃ i, v = -u t i * Real.exp (-a * t)}
  let L := sSup S
  have hS₀ : 0 ∈ S := mem_insert _ _
  have hSb : BddAbove S := by
    refine ⟨R, ?_⟩
    rintro v (rfl | ⟨t, ht, i, rfl⟩)
    · exact hR
    · have hx : -u t i ≤ R := (neg_le_abs _).trans (hu t ht i)
      have he : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht.1)
      exact (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans (by simpa using
        (mul_le_mul_of_nonneg_left he hR))
  have hL₀ : 0 ≤ L := le_csSup hSb hS₀
  have hexp_neg (s : ℝ) : Real.exp (-a * s) = (Real.exp (a * s))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  have hU (s : ℝ) (hs : s ∈ Icc 0 T) (j : ι) : -u s j ≤ L * Real.exp (a * s) := by
    have hmem : -u s j * Real.exp (-a * s) ∈ S :=
      mem_insert_of_mem _ ⟨s, hs, j, rfl⟩
    have h := le_csSup hSb hmem
    rw [hexp_neg, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ (Real.exp_pos _)).1 h
  have hmax : L ≤ B * L / a := by
    apply csSup_le ⟨0, hS₀⟩
    rintro v (rfl | ⟨t, ht, i, rfl⟩)
    · positivity
    · have hJ : IntegrableOn (fun s => (B * L) * Real.exp (a * s)) (Ioc 0 t) := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 ?_
        exact (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hpt (s : ℝ) (hs : s ∈ Ioc 0 t) :
          -(∑ j, A s i j * u s j) ≤ (B * L) * Real.exp (a * s) := by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [← Finset.sum_neg_distrib]
        calc
          _ ≤ ∑ _j : ι, K * (L * Real.exp (a * s)) := by
            apply Finset.sum_le_sum
            intro j _
            rw [← mul_neg]
            exact ((mul_le_mul_of_nonneg_left (hU s hsT j) (hA s hsT i j).1)).trans
              (mul_le_mul_of_nonneg_right (hA s hsT i j).2 (by positivity))
          _ = _ := by simp [B]; ring
      have hint := integral_mono_ae (hi t ht i).neg hJ
        ((ae_restrict_mem measurableSet_Ioc).mono hpt)
      have hneg : -u t i ≤ ∫ s in Ioc 0 t, (B * L) * Real.exp (a * s) := by
        simp only [Pi.neg_apply, integral_neg] at hint
        linarith [heq t ht i, hf t ht i]
      have hexp : (∫ s in Ioc 0 t, Real.exp (a * s)) =
          (Real.exp (a * t) - 1) / a := by
        rw [← intervalIntegral.integral_of_le ht.1,
          intervalIntegral.integral_comp_mul_left (f := Real.exp) (a := 0) (b := t) ha.ne',
          integral_exp]
        simp [div_eq_mul_inv, mul_comm]
      rw [integral_const_mul, hexp] at hneg
      have h' : -u t i ≤ (B * L / a) * Real.exp (a * t) := by
        apply hneg.trans
        calc
          _ ≤ B * L * (Real.exp (a * t) / a) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) ha.le)
              (mul_nonneg hB hL₀)
          _ = _ := by ring
      rw [hexp_neg, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).2 h'
  have hL : L = 0 := by
    have h := (le_div_iff₀ ha).1 hmax
    dsimp [a] at h
    nlinarith
  intro t ht i
  have h := hU t ht i
  rw [hL, zero_mul] at h
  linarith

private theorem exists_finite_uniform_bound {ι : Type*} [Fintype ι] {T : ℝ}
    (u : ℝ → ι → ℝ) (hu : ∀ i, ContinuousOn (fun t => u t i) (Icc 0 T)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 T, ∀ i, |u t i| ≤ R := by
  classical
  have hb (i : ι) : BddAbove ((fun t => |u t i|) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image (hu i).abs
  choose b hb using hb
  refine ⟨∑ i, max (b i) 0, Finset.sum_nonneg (fun i _ => le_max_right _ _), ?_⟩
  intro t ht i
  exact (hb i (mem_image_of_mem _ ht)).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_right (b j) (0 : ℝ)) (Finset.mem_univ i)))

/-- Pathwise comparison on a finite spatial lattice after removing its
diagonal term with a positive integrating factor. The integral identity is
the variation-of-constants formula for the gap. It allows arbitrary
continuous positive factors and integrable nonnegative realized sources. -/
theorem finite_lattice_nonneg_of_integrating_factor {ι : Type*} [Fintype ι] {T : ℝ}
    (d E q : ℝ → ι → ℝ) (a : ι → ι → ℝ) (v : ι → ℝ)
    (hE : ∀ i, ContinuousOn (fun t => E t i) (Icc 0 T))
    (hEpos : ∀ t ∈ Icc 0 T, ∀ i, 0 < E t i)
    (hd : ∀ i, ContinuousOn (fun t => d t i) (Icc 0 T))
    (ha : ∀ i j, 0 ≤ a i j) (hv : ∀ i, 0 ≤ v i)
    (hq : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ q t i)
    (hqi : ∀ t ∈ Icc 0 T, ∀ i, IntegrableOn (fun s => q s i / E s i) (Ioc 0 t))
    (heq : ∀ t ∈ Icc 0 T, ∀ i,
      d t i = E t i * (v i + ∫ s in Ioc 0 t, ((∑ j, a i j * d s j) + q s i) / E s i)) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ d t i := by
  let u (s : ℝ) (i : ι) := d s i / E s i
  let A (s : ℝ) (i j : ι) := a i j * (E s j / E s i)
  let f (t : ℝ) (i : ι) := v i + ∫ s in Ioc 0 t, q s i / E s i
  have huc (i : ι) : ContinuousOn (fun s => u s i) (Icc 0 T) :=
    (hd i).div (hE i) (fun s hs => (hEpos s hs i).ne')
  have hAc (i j : ι) : ContinuousOn (fun s => A s i j) (Icc 0 T) :=
    continuousOn_const.mul ((hE j).div (hE i) (fun s hs => (hEpos s hs i).ne'))
  obtain ⟨R, hR, hu⟩ := exists_finite_uniform_bound u huc
  obtain ⟨K, hK, hk⟩ := exists_finite_uniform_bound
    (fun s (ij : ι × ι) => A s ij.1 ij.2) (fun ij => hAc ij.1 ij.2)
  have hA (s : ℝ) (hs : s ∈ Icc 0 T) (i j : ι) : 0 ≤ A s i j ∧ A s i j ≤ K :=
    ⟨mul_nonneg (ha i j) (div_nonneg (hEpos s hs j).le (hEpos s hs i).le),
      (le_abs_self _).trans (hk s hs (i, j))⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) : 0 ≤ f t i := by
    apply add_nonneg (hv i)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact div_nonneg (hq s hsT i) (hEpos s hsT i).le
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) :
      IntegrableOn (fun s => ∑ j, A s i j * u s j) (Ioc 0 t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (continuousOn_finset_sum _ fun j _ => (hAc i j).mul (huc j)).mono
      (Icc_subset_Icc_right ht.2)
  have huEq (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) :
      u t i = f t i + ∫ s in Ioc 0 t, ∑ j, A s i j * u s j := by
    have he : (∫ s in Ioc 0 t, ((∑ j, a i j * d s j) + q s i) / E s i) =
        ∫ s in Ioc 0 t, (∑ j, A s i j * u s j) + q s i / E s i := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [add_div, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [A, u]
      field_simp [(hEpos s hsT i).ne', (hEpos s hsT j).ne']
    have hEt : E t i ≠ 0 := (hEpos t ht i).ne'
    dsimp only [u, f]
    rw [heq t ht i, mul_comm (E t i), mul_div_cancel_right₀ _ hEt,
      he, integral_add (hi t ht i) (hqi t ht i)]
    ring
  intro t ht i
  have hp := finite_cooperative_nonneg hK hR u f A hu hf hA hi huEq t ht i
  have hm := mul_nonneg hp (hEpos t ht i).le
  simpa only [u, div_mul_cancel₀ _ (hEpos t ht i).ne'] using hm

/-- Close the positive cone under convergence in probability on the common
probability space. This can be applied at each site of a countable grid. -/
theorem ae_nonneg_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hu : ∀ n, 0 ≤ᵐ[P] u n) (hlim : TendstoInMeasure P u atTop v) :
    0 ≤ᵐ[P] v := by
  obtain ⟨ns, _, hns⟩ := hlim.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hu, hns] with ω hω hv
  change 0 ≤ v ω
  exact ge_of_tendsto (f := fun n : ℕ => u (ns n) ω) hv
    (Eventually.of_forall fun n => hω (ns n))

/-- Sitewise convergence in probability on a countable dense grid suffices
for almost-sure order of continuous limit paths on the entire domain. -/
theorem ae_nonneg_continuous_of_dense_tendstoInMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] {P : Measure Ω}
    (grid : ℕ → X) (hgrid : DenseRange grid) {u : ℕ → ℕ → Ω → ℝ} {d : Ω → X → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (d ω))
    (hu : ∀ k n, 0 ≤ᵐ[P] u k n)
    (hlim : ∀ k, TendstoInMeasure P (u k) atTop (fun ω => d ω (grid k))) :
    ∀ᵐ ω ∂P, ∀ x, 0 ≤ d ω x := by
  have hp (k : ℕ) := ae_nonneg_of_tendstoInMeasure (hu k) (hlim k)
  filter_upwards [hc, ae_all_iff.2 hp] with ω hω hpos
  have hclosed : IsClosed {x : X | 0 ≤ d ω x} := isClosed_le continuous_const hω
  have hsub : range grid ⊆ {x : X | 0 ≤ d ω x} := by
    rintro _ ⟨k, rfl⟩
    exact hpos k
  exact fun x => closure_minimal hsub hclosed (hgrid x)

end SBM.SelectionFiniteComparison
