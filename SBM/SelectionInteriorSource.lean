import SBM.SelectionAnnularMass

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionInteriorSource

/-- Upper endpoint of the dyadic slice in the shifted time coordinate. -/
noncomputable def dyadicEndpoint (H : ℝ) (j : ℕ) : ℝ :=
  H * (1 / 2 : ℝ) ^ j

theorem dyadicEndpoint_succ (H : ℝ) (j : ℕ) :
    dyadicEndpoint H (j + 1) = dyadicEndpoint H j / 2 := by
  simp only [dyadicEndpoint, pow_succ]
  ring

theorem dyadicEndpoint_antitone {H : ℝ} (hH : 0 ≤ H) :
    Antitone (dyadicEndpoint H) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num) (by norm_num) hij) hH

/-- The slices are right-closed and left-open, including those whose
upper endpoint equals the start of the time window. -/
theorem dyadic_cover {H x : ℝ} (hx : 0 < x) (hxH : x ≤ H) :
    ∃ j : ℕ, dyadicEndpoint H (j + 1) < x ∧ x ≤ dyadicEndpoint H j := by
  have hH := hx.trans_le hxH
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hx hH) (by norm_num : (1 / 2 : ℝ) < 1)
  have hex : ∃ j, dyadicEndpoint H j < x :=
    ⟨N, by simpa only [dyadicEndpoint, mul_comm H] using (lt_div_iff₀ hH).mp hN⟩
  have hfind := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h] at hfind
    exact False.elim (not_lt_of_ge hxH (by simpa [dyadicEndpoint] using hfind))
  | succ j =>
    refine ⟨j, by simpa only [h] using hfind, ?_⟩
    exact le_of_not_gt (Nat.find_min hex (by rw [h]; exact Nat.lt_succ_self j))

theorem dyadic_disjoint {A : Type*} {H : ℝ} (hH : 0 ≤ H) (x : A → ℝ) :
    Pairwise (fun i j : ℕ => Disjoint
      {p | x p ∈ Ioc (dyadicEndpoint H (i + 1)) (dyadicEndpoint H i)}
      {p | x p ∈ Ioc (dyadicEndpoint H (j + 1)) (dyadicEndpoint H j)}) := by
  suffices h : ∀ i j : ℕ, i < j →
      Disjoint {p | x p ∈ Ioc (dyadicEndpoint H (i + 1)) (dyadicEndpoint H i)}
        {p | x p ∈ Ioc (dyadicEndpoint H (j + 1)) (dyadicEndpoint H j)} by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact h i j hij
    · exact (h j i hij).symm
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro p hi hj
  exact (not_lt_of_ge (hj.2.trans (dyadicEndpoint_antitone hH hij))) hi.1

theorem dyadic_power_sum {H ω : ℝ} (hH : 0 < H) (hω : 0 < ω) :
    HasSum (fun j => dyadicEndpoint H j ^ ω) (H ^ ω / (1 - (1 / 2 : ℝ) ^ ω)) := by
  have hq : (1 / 2 : ℝ) ^ ω < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hω
  have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (1 / 2 : ℝ) ^ ω) hq
  convert hg.mul_left (H ^ ω) using 1
  · ext j
    rw [dyadicEndpoint, Real.mul_rpow hH.le (by positivity)]
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 2 : ℝ))]

/-- Pathwise source bound for a finite source measure. The same
statement applies to a stopped mean source measure. The cutoff may
vary with time and space, as long as it has the moving support. -/
theorem weighted_source_le {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {v y χ : A → ℝ} (hv : Measurable v) (hy : Measurable y)
    (hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {m t θ q b B c : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (hc : 0 < c) (hq : 0 ≤ q) (hB : 0 ≤ B) (hω : 0 < b - q)
    (hV : ∀ᵐ p ∂μ, 0 ≤ v p ∧ v p ≤ t)
    (hsupp : ∀ p, χ p ≠ 0 → |y p| ≤ 2 * (m + v p) ^ θ)
    (hbudget : ∀ u ∈ Icc 0 t,
      μ.real {p | v p ≤ u ∧ |y p| ≤ 2 * (m + u) ^ θ} ≤ B * (m + u) ^ b)
    {f : A → ℝ} (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p)
    (hf_le : ∀ᵐ p ∂μ, f p ≤ χ p / (c * (m + v p) ^ q)) :
    (∫ p, f p ∂μ) ≤
      (B * 2 ^ q / (c * (1 - (1 / 2 : ℝ) ^ (b - q)))) * (m + t) ^ (b - q) := by
  let H := m + t
  let a := dyadicEndpoint H
  have hH : 0 < H := by dsimp [H]; linarith
  let U := fun j : ℕ => {p : A | m + v p ∈ Ioc (a (j + 1)) (a j)}
  have hU (j : ℕ) : MeasurableSet (U j) :=
    measurableSet_Ioc.preimage (measurable_const.add hv)
  have hUnion : ∀ᵐ p ∂μ, p ∈ ⋃ j, U j := hV.mono fun p hp => by
    obtain ⟨j, hl, hu⟩ := dyadic_cover (show 0 < m + v p by linarith [hp.1])
      (show m + v p ≤ H by dsimp [H]; linarith [hp.2])
    exact mem_iUnion.mpr ⟨j, hl, hu⟩
  have hfi : Integrable f μ := by
    refine (integrable_const (1 / (c * m ^ q))).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hV, hf_le] with p hp hfp
    have hm' : m ≤ m + v p := by linarith [hp.1]
    have hd : 0 < c * m ^ q := mul_pos hc (Real.rpow_pos_of_pos hm _)
    have hD := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hm' hq) hc.le
    rw [Real.norm_of_nonneg (hf₀ p)]
    exact hfp.trans ((div_le_div_of_nonneg_right (hχ p).2 (hd.trans_le hD).le).trans
      (div_le_div_of_nonneg_left zero_le_one hd hD))
  have hs := hasSum_integral_iUnion hU (dyadic_disjoint hH.le (fun p => m + v p)) hfi.integrableOn
  have htotal : (∫ p in ⋃ j, U j, f p ∂μ) = ∫ p, f p ∂μ := by
    rw [← integral_indicator (MeasurableSet.iUnion hU)]
    exact integral_congr_ae (hUnion.mono fun _ hp => indicator_of_mem hp _)
  rw [htotal] at hs
  have ha (j : ℕ) : 0 < a j := by dsimp [a, dyadicEndpoint]; positivity
  have hslice (j : ℕ) : (∫ p in U j, f p ∂μ) ≤ (B * 2 ^ q / c) * (a j) ^ (b - q) := by
    have haj := ha j
    have hc₀ : 0 ≤ (B * 2 ^ q / c) * (a j) ^ (b - q) := by positivity
    by_cases hj : m ≤ a j
    · let u := a j - m
      have hu : u ∈ Icc 0 t := by
        have hAt : a j ≤ H := by
          simpa [a, dyadicEndpoint] using dyadicEndpoint_antitone hH.le (Nat.zero_le j)
        exact ⟨sub_nonneg.mpr hj, by dsimp [u, H] at *; linarith⟩
      let V := {p | v p ≤ u ∧ |y p| ≤ 2 * (m + u) ^ θ}
      have hVm : MeasurableSet V := (measurableSet_le hv measurable_const).inter
        (measurableSet_le hy.abs measurable_const)
      let k := 1 / (c * (a j / 2) ^ q)
      have hk : 0 ≤ k := by dsimp [k]; positivity
      have hbound : ∀ᵐ p ∂μ.restrict (U j), f p ≤ V.indicator (fun _ => k) p := by
        have hF := ae_mono (Measure.restrict_le_self (s := U j)) hf_le
        filter_upwards [ae_restrict_mem (hU j), hF] with p hp hf'
        have hl : a j / 2 < m + v p := by
          have hl' := hp.1
          simpa only [a, dyadicEndpoint_succ] using hl'
        have hpu : v p ≤ u := by dsimp [u]; linarith [hp.2]
        have hd : 0 < c * (a j / 2) ^ q := by positivity
        have hpow := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity : 0 ≤ a j / 2) hl.le hq) hc.le
        by_cases hs : χ p = 0
        · have hf'₀ : f p ≤ 0 := by simpa [hs] using hf'
          exact hf'₀.trans (indicator_nonneg (fun _ _ => hk) _)
        · have hV' : p ∈ V := ⟨hpu, (hsupp p hs).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
              (by linarith : 0 ≤ m + v p) (by linarith) hθ) (by norm_num))⟩
          rw [indicator_of_mem hV']
          exact hf'.trans ((div_le_div_of_nonneg_right (hχ p).2 (hd.trans_le hpow).le).trans
            (div_le_div_of_nonneg_left zero_le_one hd hpow))
      have hin : Integrable (V.indicator (fun _ => k)) μ :=
        (integrable_const k).indicator hVm
      calc
        _ ≤ ∫ p in U j, V.indicator (fun _ => k) p ∂μ :=
          integral_mono_ae hfi.integrableOn hin.integrableOn hbound
        _ ≤ ∫ p, V.indicator (fun _ => k) p ∂μ :=
          setIntegral_le_integral hin (ae_of_all _ (indicator_nonneg (fun _ _ => hk)))
        _ = k * μ.real V := by
          rw [integral_indicator hVm, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ k * (B * (a j) ^ b) := by
          apply mul_le_mul_of_nonneg_left _ hk
          simpa only [V, u, show m + (a j - m) = a j by ring] using hbudget u hu
        _ = _ := by
          dsimp [k]
          rw [Real.div_rpow (ha j).le (by norm_num), Real.rpow_sub (ha j)]
          have hpos : 0 < (2 : ℝ) ^ q := by positivity
          field_simp [hc.ne', (Real.rpow_pos_of_pos (ha j) q).ne', hpos.ne']
    · have hnone : ∀ᵐ p ∂μ.restrict (U j), f p = 0 := by
        have hVV : ∀ᵐ p ∂μ.restrict (U j), 0 ≤ v p ∧ v p ≤ t :=
          ae_mono Measure.restrict_le_self hV
        filter_upwards [ae_restrict_mem (hU j), hVV] with p hp hv'
        exact False.elim (hj ((le_add_of_nonneg_right hv'.1).trans hp.2))
      rw [integral_congr_ae hnone, integral_zero]
      exact hc₀
  have hsum := (dyadic_power_sum hH hω).mul_left (B * 2 ^ q / c)
  have hh : (∫ p, f p ∂μ) ≤ (B * 2 ^ q / c) *
      (H ^ (b - q) / (1 - (1 / 2 : ℝ) ^ (b - q))) :=
    hasSum_le hslice hs hsum
  exact hh.trans_eq (by dsimp [H]; rw [div_eq_mul_inv _ (c * _), mul_inv_rev]; ring)

end SBM.SelectionInteriorSource
