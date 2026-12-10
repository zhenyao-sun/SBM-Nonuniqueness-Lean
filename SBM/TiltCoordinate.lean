import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Metric Filter Function
open scoped Topology
open scoped NNReal

namespace SBM

/-- The clipped drift in the archive's one-interval coordinate equation.
For the archived parameters, (a=e\lambda/\sqrt m). -/
noncomputable def clippedTiltDrift (a z : ℝ) : ℝ :=
  a / max (1 / 2) (1 + a * z)

theorem abs_clippedTiltDrift_le (a z : ℝ) : |clippedTiltDrift a z| ≤ 2 * |a| := by
  have hden : (1 / 2 : ℝ) ≤ max (1 / 2) (1 + a * z) := le_max_left _ _
  have hpos : 0 < max (1 / 2 : ℝ) (1 + a * z) := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hden
  rw [clippedTiltDrift, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hden (abs_nonneg a)]

theorem lipschitz_clippedTiltDrift (a : ℝ) :
    LipschitzWith ((4 * a ^ 2).toNNReal) (clippedTiltDrift a) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  simp only [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * a ^ 2)]
  let d (z : ℝ) := max (1 / 2) (1 + a * z)
  have hlow (z : ℝ) : (1 / 2 : ℝ) ≤ d z := le_max_left _ _
  have hpos (z : ℝ) : 0 < d z := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le (hlow z)
  have hprod : (1 / 4 : ℝ) ≤ d u * d v := by
    convert mul_le_mul (hlow u) (hlow v) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (hpos u).le using 1
    norm_num
  have hdiff : |d v - d u| ≤ |a| * |u - v| := by
    have h := abs_max_sub_max_le_max (1 / 2 : ℝ) (1 + a * v) (1 / 2) (1 + a * u)
    simpa only [d, sub_self, abs_zero, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul, abs_sub_comm v u, max_eq_right (show 0 ≤ |a| * |u - v| by positivity)] using h
  calc
    |clippedTiltDrift a u - clippedTiltDrift a v| =
        |a| * |d v - d u| / (d u * d v) := by
      change |a / d u - a / d v| = _
      rw [div_sub_div _ _ (hpos u).ne' (hpos v).ne', mul_comm (d u) a, ← mul_sub, abs_div, abs_mul,
        abs_of_pos (mul_pos (hpos u) (hpos v))]
    _ ≤ (|a| * (|a| * |u - v|)) / (d u * d v) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (abs_nonneg a))
        (mul_nonneg (hpos u).le (hpos v).le)
    _ ≤ 4 * a ^ 2 * |u - v| := by
      apply (div_le_iff₀ (mul_pos (hpos u) (hpos v))).mpr
      have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * a ^ 2 * |u - v| by positivity)
      rw [← mul_assoc, ← pow_two, sq_abs]
      nlinarith only [hh]

private noncomputable def additiveDriftIterate (s : ℝ) (B b : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => B
  | n + 1 => fun t => B t + ∫ r in s..t, b (additiveDriftIterate s B b n r)

private theorem exists_continuous_additiveDrift_picard {s T : ℝ} (hsT : s ≤ T)
    {B b : ℝ → ℝ} (hB : ContinuousOn B (Icc s T)) {K L : ℝ≥0}
    (hb : LipschitzWith K b) (hbound : ∀ z, ‖b z‖ ≤ L) :
    (∀ n, ContinuousOn (additiveDriftIterate s B b n) (Icc s T)) ∧
      ∃ C : ℝ → ℝ, ContinuousOn C (Icc s T) ∧
        (∀ t ∈ Icc s T, C t = B t + ∫ r in s..t, b (C r)) ∧
        (∀ t ∈ Icc s T, Tendsto (fun n => additiveDriftIterate s B b n t) atTop (𝓝 (C t))) := by
  let start : Icc s T := ⟨s, le_rfl, hsT⟩
  let A : ℝ≥0 := L * ⟨T - s, sub_nonneg.mpr hsT⟩
  let f (t : ℝ) (z : ℝ) := b (B t + z)
  have hf : IsPicardLindelof f start 0 A 0 L K := by
    constructor
    · intro t _
      simpa only [mul_one] using (hb.comp (isometry_add_left (B t)).lipschitz).lipschitzOnWith
    · intro z _
      exact hb.continuous.comp_continuousOn (hB.add continuousOn_const)
    · exact fun t _ z _ => hbound (B t + z)
    · change L * max (T - s) (s - s) ≤ (A : ℝ) - 0
      simp [A, max_eq_left (sub_nonneg.mpr hsT)]
  have hstart : (0 : ℝ) ∈ closedBall (0 : ℝ) (0 : ℝ≥0) := by simp
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hstart
  let z := α.compProj
  have hz : Continuous z := ODE.FunSpace.continuous_compProj _
  let Φ := ODE.FunSpace.next hf hstart
  let init : ODE.FunSpace start (0 : ℝ) 0 L :=
    ⟨fun _ => 0, (LipschitzWith.const _).weaken (zero_le _), by simp⟩
  have hiter (n : ℕ) (t : ℝ) (ht : t ∈ Icc s T) :
      additiveDriftIterate s B b n t = B t + ((Φ^[n]) init).compProj t := by
    induction n generalizing t with
    | zero => simp [additiveDriftIterate, init, ODE.FunSpace.compProj]
    | succ n ih =>
      simp only [additiveDriftIterate, Function.iterate_succ_apply']
      rw [ODE.FunSpace.compProj_of_mem ht]
      change _ = B t + ODE.picard f s 0 ((Φ^[n]) init).compProj t
      simp only [ODE.picard_apply, zero_add]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc s T := uIcc_subset_Icc ⟨le_rfl, hsT⟩ ht hr
      exact congrArg b (ih r hr')
  refine ⟨fun n => (hB.add (ODE.FunSpace.continuous_compProj ((Φ^[n]) init)).continuousOn).congr
    (hiter n), fun t => B t + z t, hB.add hz.continuousOn, ?_, ?_⟩
  · intro t ht
    have hfix : z t = ∫ r in s..t, b (B r + z r) := by
      have hEq := congrArg (fun A : ODE.FunSpace start 0 0 L => A.compProj t) hα.eq
      change (Φ α).compProj t = z t at hEq
      rw [ODE.FunSpace.compProj_of_mem ht] at hEq
      simpa [Φ, f, start, z] using hEq.symm
    exact congrArg (B t + ·) hfix
  · intro t ht
    simp only [hiter _ _ ht]
    apply tendsto_const_nhds.add
    have hbnd (n : ℕ) : dist (((Φ^[n]) init).compProj t) (z t) ≤
        ((K : ℝ) * |t - s|) ^ n / n.factorial * dist init α := by
      have h := ODE.FunSpace.dist_iterate_next_apply_le hf hstart init α n ⟨t, ht⟩
      have hfixed : (Φ^[n]) α = α := hα.iterate n
      change dist (((Φ^[n]) init) ⟨t, ht⟩) (((Φ^[n]) α) ⟨t, ht⟩) ≤ _ at h
      simpa only [ODE.FunSpace.compProj_of_mem ht, z, hfixed] using h
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hbnd
      (by simpa only [zero_mul] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * |t - s|)).mul_const (dist init α))

/-- Additive continuous forcing and a globally bounded Lipschitz drift
give a continuous solution on the entire prescribed compact interval. -/
theorem exists_continuous_additiveDrift {s T : ℝ} (hsT : s ≤ T)
    {B b : ℝ → ℝ} (hB : ContinuousOn B (Icc s T)) {K L : ℝ≥0}
    (hb : LipschitzWith K b) (hbound : ∀ z, ‖b z‖ ≤ L) :
    ∃ C : ℝ → ℝ, ContinuousOn C (Icc s T) ∧
      ∀ t ∈ Icc s T, C t = B t + ∫ r in s..t, b (C r) := by
  obtain ⟨_, C, hC, hEq, _⟩ := exists_continuous_additiveDrift_picard hsT hB hb hbound
  exact ⟨C, hC, hEq⟩

/-- Existence of the coordinate with clipped feedback before applying the
archive's stopping rules. -/
theorem exists_continuous_clippedTiltCoordinate {s T : ℝ} (hsT : s ≤ T)
    {B : ℝ → ℝ} (hB : ContinuousOn B (Icc s T)) (a : ℝ) :
    ∃ C : ℝ → ℝ, ContinuousOn C (Icc s T) ∧
      ∀ t ∈ Icc s T, C t = B t + ∫ r in s..t, clippedTiltDrift a (C r) :=
  exists_continuous_additiveDrift hsT hB (lipschitz_clippedTiltDrift a)
    (L := ⟨2 * |a|, by positivity⟩) (fun z => abs_clippedTiltDrift_le a z)

/-- The solution of the additive equation is adapted on the prescribed
interval when the continuous forcing is adapted there. The Picard
iterates use only evaluations up to the time of interest. -/
theorem exists_adapted_additiveDrift {Ω : Type} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ mΩ) {s T : ℝ} (hsT : s ≤ T) (B : ℝ → Ω → ℝ)
    (hB : ∀ ω, ContinuousOn (fun t => B t ω) (Icc s T))
    (hBm : ∀ t ∈ Icc s T, Measurable[ℱ t] (B t))
    {b : ℝ → ℝ} {K L : ℝ≥0} (hb : LipschitzWith K b) (hbound : ∀ z, ‖b z‖ ≤ L) :
    ∃ C : ℝ → Ω → ℝ, (∀ ω, ContinuousOn (fun t => C t ω) (Icc s T)) ∧
      (∀ t ∈ Icc s T, Measurable[ℱ t] (C t)) ∧
      ∀ ω t, t ∈ Icc s T → C t ω = B t ω + ∫ r in s..t, b (C r ω) := by
  classical
  let U n t ω := additiveDriftIterate s (fun r => B r ω) b n t
  have hdata (ω : Ω) := exists_continuous_additiveDrift_picard hsT (hB ω) hb hbound
  choose C hC hEq hlim using fun ω => (hdata ω).2
  have hUcont (n : ℕ) (ω : Ω) : ContinuousOn (fun t => U n t ω) (Icc s T) :=
    (hdata ω).1 n
  have hUm (n : ℕ) (t : ℝ) (ht : t ∈ Icc s T) : Measurable[ℱ t] (U n t) := by
    induction n generalizing t with
    | zero => exact hBm t ht
    | succ n ih =>
      letI : MeasurableSpace Ω := ℱ t
      let J (r : ℝ) := (projIcc s t ht.1 r : ℝ)
      have hJ (r : ℝ) : J r ∈ Icc s t := Subtype.property _
      have hJT (r : ℝ) : J r ∈ Icc s T := ⟨(hJ r).1, (hJ r).2.trans ht.2⟩
      have hJcont : Continuous J := continuous_subtype_val.comp continuous_projIcc
      have hjoint : Measurable (Function.uncurry fun r ω => b (U n (J r) ω)) :=
        measurable_uncurry_of_continuous_of_measurable (fun ω => hb.continuous.comp
          ((hUcont n ω).comp_continuous hJcont hJT)) (fun r => hb.continuous.measurable.comp
            ((ih (J r) (hJT r)).mono (ℱ.mono (hJ r).2) le_rfl))
      have hint : Measurable (fun ω => ∫ r in Ioc s t, b (U n (J r) ω)) := by
        apply StronglyMeasurable.measurable
        exact (hjoint.comp measurable_swap).stronglyMeasurable.integral_prod_right'
      have heq (ω : Ω) : (∫ r in s..t, b (U n r ω)) =
          ∫ r in Ioc s t, b (U n (J r) ω) := by
        rw [intervalIntegral.integral_of_le ht.1]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [show J r = r from congrArg Subtype.val (projIcc_of_mem _ ⟨hr.1.le, hr.2⟩)]
      simpa only [U, additiveDriftIterate, heq] using (hBm t ht).add hint
  refine ⟨fun t ω => C ω t, hC, ?_, fun ω t ht => hEq ω t ht⟩
  intro t ht
  letI : MeasurableSpace Ω := ℱ t
  apply measurable_of_tendsto_metrizable (fun n => hUm n t ht)
  rw [tendsto_pi_nhds]
  exact fun ω => hlim ω t ht

/-- The archive's clipped feedback admits an adapted continuous
coordinate driven by the continuous white-noise test process. -/
theorem exists_adapted_clippedTiltCoordinate {Ω : Type} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ mΩ) {s T : ℝ} (hsT : s ≤ T) (B : ℝ → Ω → ℝ)
    (hB : ∀ ω, ContinuousOn (fun t => B t ω) (Icc s T))
    (hBm : ∀ t ∈ Icc s T, Measurable[ℱ t] (B t)) (a : ℝ) :
    ∃ C : ℝ → Ω → ℝ, (∀ ω, ContinuousOn (fun t => C t ω) (Icc s T)) ∧
      (∀ t ∈ Icc s T, Measurable[ℱ t] (C t)) ∧
      ∀ ω t, t ∈ Icc s T → C t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C r ω) :=
  exists_adapted_additiveDrift ℱ hsT B hB hBm (lipschitz_clippedTiltDrift a)
    (L := ⟨2 * |a|, by positivity⟩) (fun z => abs_clippedTiltDrift_le a z)

end SBM
