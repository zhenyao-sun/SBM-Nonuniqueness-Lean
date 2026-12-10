import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Basic

open scoped BigOperators MeasureTheory
open MeasureTheory Set Filter

namespace SBM.SelectionConcentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}

/-- Integrate out one nonnegative factor using its conditional mean. Truncation
establishes integrability of the product from the one-step mean bound. -/
private theorem integral_mul_le [IsFiniteMeasure Q] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f g : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : Measurable[m] f) (hg : Integrable g Q) (hfi : Integrable f Q)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω)
    (hcond : ∀ᵐ ω ∂Q, Q[g | m] ω ≤ c) :
    Integrable (f * g) Q ∧ (∫ ω, (f * g) ω ∂Q) ≤ c * ∫ ω, f ω ∂Q := by
  let fn (n : ℕ) (ω : Ω) := min (f ω) (n : ℝ)
  have hfnm (n : ℕ) : Measurable[m] (fn n) := hf.min measurable_const
  have hfn₀ (n : ℕ) (ω : Ω) : 0 ≤ fn n ω := le_min (hf₀ ω) (Nat.cast_nonneg n)
  have hfg₀ : 0 ≤ᵐ[Q] f * g := ae_of_all _ fun ω => mul_nonneg (hf₀ ω) (hg₀ ω)
  have hfn_bound (n : ℕ) : ∀ᵐ ω ∂Q, ‖fn n ω‖ ≤ (n : ℝ) :=
    ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hfn₀ n ω)]; exact min_le_right _ _
  have hfns (n : ℕ) : AEStronglyMeasurable[mΩ] (fn n) Q := ((hfnm n).mono hm le_rfl).aestronglyMeasurable
  have hprod (n : ℕ) : Integrable (fn n * g) Q := hg.bdd_mul' (hfns n) (hfn_bound n)
  have hbound (n : ℕ) : (∫ ω, (fn n * g) ω ∂Q) ≤ c * ∫ ω, f ω ∂Q := by
    have hce := condExp_stronglyMeasurable_mul_of_bound hm (hfnm n).stronglyMeasurable hg _ (hfn_bound n)
    have hpull : Integrable (fn n * Q[g | m]) Q :=
      integrable_condExp.bdd_mul' (hfns n) (hfn_bound n)
    rw [← integral_condExp hm (f := fn n * g), integral_congr_ae hce, ← integral_const_mul]
    refine integral_mono_ae hpull (hfi.const_mul c) ?_
    filter_upwards [hcond] with ω hω
    exact (mul_le_mul_of_nonneg_left hω (hfn₀ n ω)).trans
      (by rw [mul_comm c]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hc)
  let trunc (n : ℕ) (ω : Ω) := ENNReal.ofReal (fn n ω * g ω)
  have htrunc (n : ℕ) : AEMeasurable (trunc n) Q := (hprod n).aemeasurable.ennreal_ofReal
  have hmono : Monotone trunc := by
    intro a b hab ω
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.mpr hab)) (hg₀ ω))
  have hsup (ω : Ω) : (⨆ n, trunc n ω) = ENNReal.ofReal ((f * g) ω) := by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg₀ ω))
    · obtain ⟨n, hn⟩ := exists_nat_gt (f ω)
      exact le_iSup_of_le n (by simp [trunc, fn, min_eq_left hn.le])
  have hlin : (∫⁻ ω, ENNReal.ofReal ((f * g) ω) ∂Q) ≤
      ENNReal.ofReal (c * ∫ ω, f ω ∂Q) := by
    simp_rw [← hsup]
    rw [lintegral_iSup' htrunc (ae_of_all _ fun ω a b h => hmono h ω)]
    refine iSup_le fun n => ?_
    change (∫⁻ ω, ENNReal.ofReal ((fn n * g) ω) ∂Q) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hprod n)
      (ae_of_all _ fun ω => mul_nonneg (hfn₀ n ω) (hg₀ ω))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hfg : Integrable (f * g) Q := by
    refine ⟨((hf.mono hm le_rfl).aestronglyMeasurable.mul hg.1), ?_⟩
    exact (hasFiniteIntegral_iff_ofReal hfg₀).mpr (hlin.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hfg, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfg hfg₀] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg hf₀))).mp hlin

/-- A segment starts at index `i` and has length `n`. The filtration is
indexed in reverse time, so the increment at `j` is observed at `G j`
and conditioned at `G (j + 1)`. -/
def segment (X : ℕ → Ω → ℝ) (i n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, X (i + j) ω

private theorem segment_succ (X : ℕ → Ω → ℝ) (i n : ℕ) (ω : Ω) :
    segment X i (n + 1) ω = segment X (i + 1) n ω + X i ω := by
  simp [segment, Finset.sum_range_succ', Nat.add_comm, Nat.add_left_comm]

/-- Tower estimate at one tilt. Each segment exponential is integrable
as a consequence of the one-step conditional bounds. -/
theorem fixed_tilt_tower [IsProbabilityMeasure Q]
    (G : ℕ → MeasurableSpace Ω) (hG : Antitone G) (hGΩ : ∀ j, G j ≤ mΩ)
    (X : ℕ → Ω → ℝ) (N : ℕ) {tilt a : ℝ}
    (hX : ∀ j < N, Measurable[G j] (X j))
    (hInt : ∀ j < N, Integrable (fun ω => Real.exp (-tilt * X j ω)) Q)
    (hTilt : ∀ j < N, ∀ᵐ ω ∂Q,
      Q[fun ω => Real.exp (-tilt * X j ω) | G (j + 1)] ω ≤ Real.exp a)
    (i n : ℕ) (hin : i + n ≤ N) :
    Integrable (fun ω => Real.exp (-tilt * segment X i n ω)) Q ∧
      (∫ ω, Real.exp (-tilt * segment X i n ω) ∂Q) ≤ Real.exp (a * (n : ℝ)) := by
  induction n generalizing i with
  | zero => simp [segment]
  | succ n ih =>
    have hj : i < N := by omega
    obtain ⟨hfi, hf⟩ := ih (i + 1) (by omega)
    let f := fun ω => Real.exp (-tilt * segment X (i + 1) n ω)
    let g := fun ω => Real.exp (-tilt * X i ω)
    have hf_m : Measurable[G (i + 1)] f := by
      apply Real.measurable_exp.comp
      refine measurable_const.mul (Finset.measurable_fun_sum _ fun j hj' => ?_)
      have hjn := Finset.mem_range.mp hj'
      exact (hX _ (by omega)).mono (hG (by omega : i + 1 ≤ i + 1 + j)) le_rfl
    have hfg : f * g = fun ω => Real.exp (-tilt * segment X i (n + 1) ω) := by
      funext ω
      change Real.exp (-tilt * segment X (i + 1) n ω) * Real.exp (-tilt * X i ω) = _
      rw [← Real.exp_add, segment_succ, mul_add]
    obtain ⟨hP, hPbound⟩ := integral_mul_le (hGΩ _) (Real.exp_pos a).le hf_m
      (hInt i hj) hfi (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) (hTilt i hj)
    rw [hfg] at hP hPbound
    refine ⟨hP, hPbound.trans ?_⟩
    calc
      Real.exp a * ∫ ω, f ω ∂Q ≤ Real.exp a * Real.exp (a * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hf (Real.exp_pos a).le
      _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

/-- Chernoff's lower-tail estimate at a fixed positive tilt. -/
theorem fixed_tilt_lower_tail [IsProbabilityMeasure Q]
    (G : ℕ → MeasurableSpace Ω) (hG : Antitone G) (hGΩ : ∀ j, G j ≤ mΩ)
    (X : ℕ → Ω → ℝ) (N : ℕ) {tilt a : ℝ} (htilt : 0 < tilt)
    (hX : ∀ j < N, Measurable[G j] (X j))
    (hInt : ∀ j < N, Integrable (fun ω => Real.exp (-tilt * X j ω)) Q)
    (hTilt : ∀ j < N, ∀ᵐ ω ∂Q,
      Q[fun ω => Real.exp (-tilt * X j ω) | G (j + 1)] ω ≤ Real.exp a)
    (i n : ℕ) (hin : i + n ≤ N) (b : ℝ) :
    Q.real {ω | segment X i n ω < -b} ≤ Real.exp (a * (n : ℝ) - tilt * b) := by
  obtain ⟨hint, htower⟩ := fixed_tilt_tower G hG hGΩ X N hX hInt hTilt i n hin
  have htail := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := Q)
    (X := segment X i n) (-b) (neg_nonpos.mpr htilt.le) hint
  calc
    Q.real {ω | segment X i n ω < -b} ≤ Q.real {ω | segment X i n ω ≤ -b} :=
      measureReal_mono (by
        intro ω h
        exact le_of_lt (show segment X i n ω < -b from h))
    _ ≤ Real.exp (- (-tilt) * -b) *
        (∫ ω, Real.exp (-tilt * segment X i n ω) ∂Q) := htail
    _ ≤ Real.exp (- (-tilt) * -b) * Real.exp (a * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left htower (Real.exp_pos _).le
    _ = Real.exp (a * (n : ℝ) - tilt * b) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The union of violations of the segment lower bound. Both endpoints
are zero-based, so the penalty at endpoint `k` is
`ε * (k + 1) + C`. -/
def badSegments (X : ℕ → Ω → ℝ) (N : ℕ) (ε C : ℝ) : Set Ω :=
  ⋃ k ∈ Finset.range N, ⋃ i ∈ Finset.range (k + 1),
    {ω | segment X i (k + 1 - i) ω < -(ε * ((k : ℝ) + 1) + C)}

/-- For a fixed tilt, choose the offset uniformly in the length of the
grid. The hypothesis on the one-step log moment is what is obtained by
taking the tilt sufficiently small. -/
theorem exists_fixed_tilt_segment_bound {tilt a ε δ : ℝ}
    (htilt : 0 < tilt) (hε : 0 < ε) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hsmall : a ≤ tilt * ε / 2) :
    ∃ C ≥ (0 : ℝ), ∀ {Ω : Type} [mΩ : MeasurableSpace Ω], ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
      ∀ (G : ℕ → MeasurableSpace Ω), Antitone G → (∀ j, G j ≤ mΩ) →
      ∀ (X : ℕ → Ω → ℝ) (N : ℕ),
      (∀ j < N, Measurable[G j] (X j)) →
      (∀ j < N, Integrable (fun ω => Real.exp (-tilt * X j ω)) Q) →
      (∀ j < N, ∀ᵐ ω ∂Q,
        Q[fun ω => Real.exp (-tilt * X j ω) | G (j + 1)] ω ≤ Real.exp a) →
      Q.real (badSegments X N ε C) ≤ δ / 3 := by
  let rate := tilt * ε / 2
  have hrate : 0 < rate := by dsimp [rate]; positivity
  let series (k : ℕ) := ((k : ℝ) + 1) * Real.exp (-rate * ((k : ℝ) + 1))
  have hseries : Summable series := by
    have hq : ‖Real.exp (-rate)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      exact neg_neg_of_pos hrate
    have hs := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 1 hq)
    simpa [series, one_pow, pow_one, Nat.cast_add, ← Real.exp_nat_mul, mul_comm] using hs
  let B := ∑' k, series k
  have hB : 0 ≤ B := tsum_nonneg fun k => by dsimp [series]; positivity
  let C := B / (tilt * (δ / 3))
  have hC : 0 ≤ C := div_nonneg hB (by positivity)
  have hbudget : Real.exp (-tilt * C) * B ≤ δ / 3 := by
    have he : B ≤ Real.exp (tilt * C) * (δ / 3) := by
      have hEq : tilt * C * (δ / 3) = B := by
        dsimp [C]
        field_simp
      rw [← hEq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [Real.add_one_le_exp (tilt * C)]
    rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    simpa [mul_comm] using he
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ Q _ G hG hGΩ X N hX hInt hTilt
  let E (i k : ℕ) : Set Ω :=
    {ω | segment X i (k + 1 - i) ω < -(ε * ((k : ℝ) + 1) + C)}
  have hE (k : ℕ) (hk : k ∈ Finset.range N) (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      Q.real (E i k) ≤ Real.exp (-tilt * C) * Real.exp (-rate * ((k : ℝ) + 1)) := by
    have hkN := Finset.mem_range.mp hk
    have hik := Finset.mem_range.mp hi
    refine (fixed_tilt_lower_tail G hG hGΩ X N htilt hX hInt hTilt i (k + 1 - i)
      (by omega) (ε * ((k : ℝ) + 1) + C)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hn : ((k + 1 - i : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.sub_le (k + 1) i
    have hkn : 0 ≤ (k : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hn ha
    have h2 := mul_le_mul_of_nonneg_right hsmall hkn
    dsimp [rate]
    nlinarith only [h1, h2]
  calc
    Q.real (badSegments X N ε C) ≤
        ∑ k ∈ Finset.range N, Q.real (⋃ i ∈ Finset.range (k + 1), E i k) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1), Q.real (E i k) :=
      Finset.sum_le_sum fun k _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ∑ _i ∈ Finset.range (k + 1),
          Real.exp (-tilt * C) * Real.exp (-rate * ((k : ℝ) + 1)) :=
      Finset.sum_le_sum fun k hk => Finset.sum_le_sum (hE k hk)
    _ = Real.exp (-tilt * C) * ∑ k ∈ Finset.range N, series k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp [series, nsmul_eq_mul, Nat.cast_add, mul_left_comm]
    _ ≤ Real.exp (-tilt * C) * B :=
      mul_le_mul_of_nonneg_left (hseries.sum_le_tsum _ fun k _ => by dsimp [series]; positivity)
        (Real.exp_pos _).le
    _ ≤ _ := hbudget


private theorem condExp_le_of_setIntegral_le [IsFiniteMeasure Q] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f Q) {c : ℝ}
    (h : ∀ s, MeasurableSet[m] s → (∫ ω in s, f ω ∂Q) ≤ c * Q.real s) :
    ∀ᵐ ω ∂Q, Q[f | m] ω ≤ c := by
  have hmeas : StronglyMeasurable[m] Q[f | m] := stronglyMeasurable_condExp
  apply ae_of_ae_trim hm
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm hmeas)
    (integrable_const c) fun s hs _ => ?_
  rw [← setIntegral_trim hm hmeas hs, setIntegral_condExp hm hf hs, setIntegral_const,
    smul_eq_mul, Measure.real, trim_measurableSet_eq hm hs, mul_comm]
  exact h s hs

private theorem restricted_tail [IsFiniteMeasure Q] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Measurable[mΩ] X)
    (htail : ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂Q,
      Q[{v | X v < -u}.indicator (fun _ => (1 : ℝ)) | m] ω ≤ Real.exp (-u))
    (s : Set Ω) (hs : MeasurableSet[m] s) {u : ℝ} (hu : 0 ≤ u) :
    Q.restrict s {ω | u < max (-X ω) 0} ≤ Q s * ENNReal.ofReal (Real.exp (-u)) := by
  let t : Set Ω := {ω | X ω < -u}
  have ht : MeasurableSet[mΩ] t := measurableSet_lt hX measurable_const
  have hl : {ω | u < max (-X ω) 0} = t := by
    ext ω
    simp only [mem_setOf_eq, lt_max_iff, not_lt.mpr hu, or_false, t]
    constructor <;> intro h <;> linarith
  rw [hl]
  let g : Ω → ℝ := t.indicator (fun _ => 1)
  have hg : Integrable g Q := (integrable_const (1 : ℝ)).indicator ht
  have hineq : (∫ ω in s, Q[g | m] ω ∂Q) ≤ ∫ _ in s, Real.exp (-u) ∂Q :=
    integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
      (ae_restrict_of_ae (htail u hu))
  rw [setIntegral_condExp hm hg hs] at hineq
  have hlhs : (∫ ω in s, g ω ∂Q) = (Q.restrict s).real t := by
    dsimp [g]
    rw [integral_indicator ht, setIntegral_const, smul_eq_mul, mul_one]
  rw [hlhs, setIntegral_const, smul_eq_mul] at hineq
  have hof := ENNReal.ofReal_le_ofReal hineq
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hof
  exact hof

/-- Integrate the same tail bound under each measurable restriction. This
keeps the almost-everywhere bound at each threshold separate. -/
private theorem conditional_layercake [IsFiniteMeasure Q] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {V : Ω → ℝ} (hV : Measurable[mΩ] V) (hV₀ : ∀ ω, 0 ≤ V ω)
    (htail : ∀ s, MeasurableSet[m] s → ∀ u : ℝ, 0 ≤ u →
      Q.restrict s {ω | u < V ω} ≤ Q s * ENNReal.ofReal (Real.exp (-u)))
    {F g : ℝ → ℝ} (hF : Measurable F) (hg : Continuous g)
    (hg₀ : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hprimitive : ∀ x, 0 ≤ x → F x = ∫ t in 0..x, g t)
    (hd : IntegrableOn (fun t => Real.exp (-t) * g t) (Ioi 0)) :
    Integrable (fun ω => F (V ω)) Q ∧
      ∀ᵐ ω ∂Q, Q[fun v => F (V v) | m] ω ≤ ∫ t in Ioi 0, Real.exp (-t) * g t := by
  letI : MeasurableSpace Ω := mΩ
  let c := ∫ t in Ioi 0, Real.exp (-t) * g t
  have hc₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => Real.exp (-t) * g t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg (Real.exp_pos _).le (hg₀ t ht.le)
  have hc : 0 ≤ c := integral_nonneg_of_ae hc₀
  have hpositive (ω : Ω) : 0 ≤ F (V ω) := by
    rw [hprimitive _ (hV₀ ω)]
    exact intervalIntegral.integral_nonneg (hV₀ ω) fun t ht => hg₀ t ht.1
  have hg₀' : 0 ≤ᵐ[volume.restrict (Ioi 0)] g :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hg₀ t ht.le
  have hlin (s : Set Ω) (hs : MeasurableSet[m] s) :
      (∫⁻ ω in s, ENNReal.ofReal (F (V ω)) ∂Q) ≤ Q s * ENNReal.ofReal c := by
    simp_rw [hprimitive _ (hV₀ _)]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul (Q.restrict s) (ae_of_all _ hV₀)
      hV.aemeasurable (fun t _ => hg.intervalIntegrable _ _) hg₀']
    calc
      _ ≤ ∫⁻ t in Ioi 0, Q s * ENNReal.ofReal (Real.exp (-t) * g t) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
        exact mul_le_mul_right' (htail s hs t ht.le) _
      _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hd hc₀]
  have hf : Integrable (fun ω => F (V ω)) Q := by
    refine ⟨(hF.comp hV).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hpositive)).mpr ?_⟩
    have h := hlin univ (MeasurableSet.univ (m := m))
    rw [Measure.restrict_univ] at h
    exact h.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top))
  refine ⟨hf, condExp_le_of_setIntegral_le hm hf fun s hs => ?_⟩
  have h := hlin s hs
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hpositive),
    ← ENNReal.ofReal_toReal (measure_ne_top Q s), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc ENNReal.toReal_nonneg)).mp
    (by simpa [mul_comm, Measure.real] using h)


/-- The centered increment with respect to its conditioning σ-algebra. -/
noncomputable def centered (Q : Measure Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) : Ω → ℝ :=
  X - Q[X | m]

/-- A bound on the conditional second moment with exponential weight,
depending only on the upper bound of the uncentered increments. -/
noncomputable def momentBound (K : ℝ) : ℝ :=
  128 * Real.exp ((3 / 4 : ℝ) * (2 * K + 1))

/-- Conditional one-sided exponential tails give integrability, bounds
on the conditional mean, and the centered exponential moment used
in the small-tilt Taylor estimate. -/
theorem conditional_centered_moment [IsFiniteMeasure Q] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Measurable[mΩ] X) {K : ℝ} (hK : 0 ≤ K)
    (hupper : ∀ᵐ ω ∂Q, X ω ≤ K)
    (htail : ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂Q,
      Q[{v | X v < -u}.indicator (fun _ => (1 : ℝ)) | m] ω ≤ Real.exp (-u)) :
    Integrable X Q ∧
      (∀ᵐ ω ∂Q, -1 ≤ Q[X | m] ω ∧ Q[X | m] ω ≤ K) ∧
      Integrable (fun ω => |centered Q m X ω| ^ 2 *
        Real.exp (|centered Q m X ω| / 2)) Q ∧
      ∀ᵐ ω ∂Q, Q[fun v => |centered Q m X v| ^ 2 *
        Real.exp (|centered Q m X v| / 2) | m] ω ≤ momentBound K := by
  let V (ω : Ω) := max (-X ω) 0
  have hV : Measurable[mΩ] V := hX.neg.max measurable_const
  have hV₀ (ω : Ω) : 0 ≤ V ω := le_max_right _ _
  have hrestrict (s : Set Ω) (hs : MeasurableSet[m] s) (u : ℝ) (hu : 0 ≤ u) :
      Q.restrict s {ω | u < V ω} ≤ Q s * ENNReal.ofReal (Real.exp (-u)) :=
    restricted_tail hm hX htail s hs hu
  have hdecay {a : ℝ} (ha : a < 0) :
      IntegrableOn (fun t : ℝ => Real.exp (a * t)) (Ioi 0) ∧
        (∫ t in Ioi 0, Real.exp (a * t)) = -1 / a := by
    exact ⟨integrableOn_exp_mul_Ioi ha _, by rw [integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero]⟩
  have hone : IntegrableOn (fun t : ℝ => Real.exp (-t) * 1) (Ioi 0) := by
    simpa using (hdecay (by norm_num : (-1 : ℝ) < 0)).1
  obtain ⟨hVi, hVc⟩ := conditional_layercake hm hV hV₀ hrestrict
    (F := id) measurable_id (g := fun _ => 1)
    continuous_const (fun _ _ => zero_le_one) (fun x _ => by simp) hone
  have hVc' : ∀ᵐ ω ∂Q, Q[V | m] ω ≤ 1 := by
    have hc : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * 1) = 1 := by
      simpa using (hdecay (by norm_num : (-1 : ℝ) < 0)).2
    change (∀ᵐ ω ∂Q, Q[V | m] ω ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * 1) at hVc
    rwa [hc] at hVc
  let eV (ω : Ω) := Real.exp ((3 / 4 : ℝ) * V ω)
  let g (u : ℝ) := (3 / 4 : ℝ) * Real.exp ((3 / 4 : ℝ) * u)
  have hfactor (t : ℝ) : Real.exp (-t) * g t = (3 / 4 : ℝ) * Real.exp ((-1 / 4 : ℝ) * t) := by
    dsimp [g]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hgi : IntegrableOn (fun t => Real.exp (-t) * g t) (Ioi 0) := by
    simp_rw [hfactor]
    exact (hdecay (by norm_num : (-1 / 4 : ℝ) < 0)).1.const_mul _
  have hprimitive (x : ℝ) : Real.exp ((3 / 4 : ℝ) * x) - 1 = ∫ t in 0..x, g t := by
    have hderiv (t : ℝ) :
        HasDerivAt (fun u : ℝ => Real.exp ((3 / 4 : ℝ) * u)) (g t) t := by
      simpa [g, mul_comm] using
        (((hasDerivAt_id t).const_mul (3 / 4 : ℝ)).exp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (show IntervalIntegrable g volume 0 x from (by fun_prop : Continuous g).intervalIntegrable _ _)]
    simp
  obtain ⟨hEi, hEc⟩ := conditional_layercake hm hV hV₀ hrestrict
    (F := fun t => Real.exp ((3 / 4 : ℝ) * t) - 1) (by fun_prop)
    (g := g) (by fun_prop) (fun t _ => by dsimp [g]; positivity)
    (fun x _ => hprimitive x) hgi
  have hEc' : ∀ᵐ ω ∂Q, Q[fun v => eV v - 1 | m] ω ≤ 3 := by
    have hc : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * g t) = 3 := by
      simp_rw [hfactor]
      rw [integral_const_mul, (hdecay (by norm_num : (-1 / 4 : ℝ) < 0)).2]
      norm_num
    simpa [eV, hc] using hEc
  have heVi : Integrable eV Q := by
    have hadd : (fun ω => eV ω - 1 + 1) = eV := by funext ω; ring
    rw [← hadd]
    exact hEi.add (integrable_const (1 : ℝ))
  have heVc : ∀ᵐ ω ∂Q, Q[eV | m] ω ≤ 4 := by
    have h := condExp_sub (f := eV) (g := fun _ => (1 : ℝ)) heVi (integrable_const _) m
    rw [condExp_const hm] at h
    filter_upwards [h, hEc'] with ω hω hω'
    change Q[fun v => eV v - 1 | m] ω = Q[eV | m] ω - 1 at hω
    linarith
  have hXabs : ∀ᵐ ω ∂Q, |X ω| ≤ K + V ω := by
    filter_upwards [hupper] with ω hω
    exact abs_le.mpr ⟨by linarith [le_max_left (-X ω) 0], hω.trans (le_add_of_nonneg_right (hV₀ ω))⟩
  have hXi : Integrable X Q := by
    refine ((integrable_const K).add hVi).mono' hX.aestronglyMeasurable ?_
    simpa [Real.norm_eq_abs] using hXabs
  have hlowX : -V ≤ᵐ[Q] X := ae_of_all _ fun ω => neg_le.mp (le_max_left (-X ω) 0)
  have hlow : ∀ᵐ ω ∂Q, -1 ≤ Q[X | m] ω := by
    have h := condExp_mono (m := m) hVi.neg hXi hlowX
    filter_upwards [h, condExp_neg (μ := Q) V m, hVc'] with ω hω hneg hc
    change Q[-V | m] ω ≤ Q[X | m] ω at hω
    change Q[-V | m] ω = -Q[V | m] ω at hneg
    linarith
  have hhigh : ∀ᵐ ω ∂Q, Q[X | m] ω ≤ K := by
    have h := condExp_mono (m := m) hXi (integrable_const K) hupper
    rwa [condExp_const hm] at h
  let M (ω : Ω) := |centered Q m X ω| ^ 2 * Real.exp (|centered Q m X ω| / 2)
  let B := 32 * Real.exp ((3 / 4 : ℝ) * (2 * K + 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbnd : M ≤ᵐ[Q] fun ω => B * eV ω := by
    filter_upwards [hXabs, hlow, hhigh] with ω hx hlo hhi
    let u := |centered Q m X ω|
    have hu : 0 ≤ u := abs_nonneg _
    have hmu : |Q[X | m] ω| ≤ K + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hu_le : u ≤ 2 * K + 1 + V ω := by
      dsimp [u, centered]
      change |X ω - Q[X | m] ω| ≤ _
      linarith [abs_sub (X ω) (Q[X | m] ω)]
    have hquad : u ^ 2 ≤ 32 * Real.exp (u / 4) := by
      have h := Real.pow_div_factorial_le_exp (u / 4) (by positivity) 2
      norm_num at h
      nlinarith only [h]
    change u ^ 2 * Real.exp (u / 2) ≤ _
    calc
      _ ≤ (32 * Real.exp (u / 4)) * Real.exp (u / 2) :=
        mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le
      _ = 32 * Real.exp ((3 / 4 : ℝ) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 32 * Real.exp ((3 / 4 : ℝ) * (2 * K + 1 + V ω)) := by
        gcongr
      _ = _ := by dsimp [B, eV]; rw [mul_add, Real.exp_add, mul_assoc]
  have hMm : Measurable[mΩ] M := by
    have hce : Measurable[mΩ] (Q[X | m]) := (stronglyMeasurable_condExp.mono hm).measurable
    dsimp [M, centered]
    fun_prop
  have hM₀ (ω : Ω) : 0 ≤ M ω := by dsimp [M]; positivity
  have hMi : Integrable M Q := (heVi.const_mul B).mono' hMm.aestronglyMeasurable
    (hbnd.mono fun ω h => by rwa [Real.norm_of_nonneg (hM₀ ω)])
  refine ⟨hXi, hlow.and hhigh, hMi, ?_⟩
  have h := condExp_mono (m := m) hMi (heVi.const_mul B) hbnd
  have hmul := condExp_smul (μ := Q) B eV m
  filter_upwards [h, hmul, heVc] with ω hω hω' heω
  change Q[M | m] ω ≤ momentBound K
  change Q[M | m] ω ≤ Q[B • eV | m] ω at hω
  rw [hω'] at hω
  exact hω.trans (by
    change B * Q[eV | m] ω ≤ momentBound K
    dsimp [B, momentBound]
    nlinarith [mul_le_mul_of_nonneg_left heω (Real.exp_pos ((3 / 4 : ℝ) * (2 * K + 1))).le])


private theorem exp_le_quadratic (x : ℝ) :
    Real.exp x ≤ 1 + x + 2 * (x ^ 2 * Real.exp |x|) := by
  have hE : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg _)
  have hxE := mul_le_mul_of_nonneg_left hE (sq_nonneg x)
  by_cases h : |x| ≤ 1
  · have ht := Real.exp_bound h (n := 2) (by decide)
    norm_num [Finset.sum_range_succ, sq_abs] at ht
    nlinarith only [le_abs_self (Real.exp x - (1 + x)), ht, hxE, sq_nonneg x]
  · have hx : 1 ≤ x ^ 2 := by
      have hh : 1 ≤ |x| := (lt_of_not_ge h).le
      simpa [sq_abs] using (pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hh 2)
    have hneg : -x ≤ x ^ 2 := by
      have hh : |x| ≤ |x| * |x| := by nlinarith [abs_nonneg x, (lt_of_not_ge h).le]
      exact (neg_le_abs x).trans (by simpa [← pow_two, sq_abs] using hh)
    have hex := Real.exp_le_exp.mpr (le_abs_self x)
    have ht := mul_le_mul_of_nonneg_right hx (Real.exp_pos |x|).le
    nlinarith only [hex, ht, hneg, hxE]

/-- Derive the one-step exponential bound for any chosen tilt in the
script's small positive range. The centered weight is the only
exponential moment used in the proof. -/
theorem conditional_small_tilt [IsFiniteMeasure Q] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Integrable X Q) {B tilt : ℝ}
    (htilt : 0 ≤ tilt) (htilt' : tilt ≤ 1 / 2)
    (hM : Integrable (fun ω => |centered Q m X ω| ^ 2 *
      Real.exp (|centered Q m X ω| / 2)) Q)
    (hcond : ∀ᵐ ω ∂Q, Q[fun v => |centered Q m X v| ^ 2 *
      Real.exp (|centered Q m X v| / 2) | m] ω ≤ B) :
    Integrable (fun ω => Real.exp (-tilt * centered Q m X ω)) Q ∧
      ∀ᵐ ω ∂Q, Q[fun v => Real.exp (-tilt * centered Q m X v) | m] ω ≤
        Real.exp (2 * B * tilt ^ 2) := by
  let Y := centered Q m X
  let M := fun ω => |Y ω| ^ 2 * Real.exp (|Y ω| / 2)
  let c := 2 * tilt ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hYi : Integrable Y Q := hX.sub integrable_condExp
  have hzero : Q[Y | m] =ᵐ[Q] 0 := by
    have h := condExp_sub hX (integrable_condExp (μ := Q) (m := m) (f := X)) m
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp] at h
    simpa [Y, centered] using h
  let E := fun ω => Real.exp (-tilt * Y ω)
  have hpoint (ω : Ω) : E ω ≤ 1 + (-tilt) * Y ω + c * M ω := by
    have habs : |-tilt * Y ω| ≤ |Y ω| / 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg htilt, ← one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_right htilt' (abs_nonneg _)
    have hquad : (-tilt * Y ω) ^ 2 = tilt ^ 2 * |Y ω| ^ 2 := by
      rw [sq_abs, mul_pow, neg_sq]
    have hpos : 0 ≤ (-tilt * Y ω) ^ 2 := sq_nonneg _
    refine (exp_le_quadratic (-tilt * Y ω)).trans ?_
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habs) hpos
    rw [hquad] at h ⊢
    dsimp [c, M]
    nlinarith only [h]
  let L : Ω → ℝ := (fun _ => 1) + (-tilt) • Y + c • M
  have hLi : Integrable L Q :=
    ((integrable_const (1 : ℝ)).add (hYi.const_mul (-tilt))).add (hM.const_mul c)
  have hEi : Integrable E Q := by
    refine hLi.mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (Real.measurable_exp.comp_aemeasurable
        (hYi.1.const_mul (-tilt)).aemeasurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hpoint ω
  refine ⟨hEi, ?_⟩
  have hEL := condExp_mono (m := m) hEi hLi (ae_of_all _ hpoint)
  have hAdd := condExp_add ((integrable_const (1 : ℝ)).add (hYi.const_mul (-tilt)))
    (hM.const_mul c) m
  have hAdd' := condExp_add (integrable_const (1 : ℝ)) (hYi.const_mul (-tilt)) m
  have hCY := condExp_smul (μ := Q) (-tilt) Y m
  have hCM := condExp_smul (μ := Q) c M m
  rw [condExp_const hm] at hAdd'
  filter_upwards [hEL, hAdd, hAdd', hCY, hCM, hzero, hcond] with ω hle hadd hadd' hy hcm h0 hb
  change Q[E | m] ω ≤ Real.exp (2 * B * tilt ^ 2)
  change Q[E | m] ω ≤ Q[L | m] ω at hle
  change Q[L | m] ω = Q[(fun _ => (1 : ℝ)) + (-tilt) • Y | m] ω + Q[c • M | m] ω at hadd
  change Q[(fun _ => (1 : ℝ)) + (-tilt) • Y | m] ω = 1 + Q[(-tilt) • Y | m] ω at hadd'
  change Q[(-tilt) • Y | m] ω = (-tilt) * Q[Y | m] ω at hy
  change Q[c • M | m] ω = c * Q[M | m] ω at hcm
  change Q[Y | m] ω = 0 at h0
  rw [hadd, hadd', hy, hcm, h0, mul_zero, add_zero] at hle
  refine hle.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hb hc) 1).trans ?_)
  dsimp [c]
  convert Real.add_one_le_exp (2 * B * tilt ^ 2) using 1
  ring


/-- The archived segment estimate in reverse-time indexing. The offset
depends only on the upper bound, slope, and error tolerance. For
zero-based indices `i ≤ k < N`, the segment has length `k + 1 - i`
and the slope is multiplied by `k + 1`. -/
theorem exists_segment_concentration {K ε δ : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ {Ω : Type} [mΩ : MeasurableSpace Ω], ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
      ∀ (G : ℕ → MeasurableSpace Ω), Antitone G → (∀ j, G j ≤ mΩ) →
      ∀ (Λ : ℕ → Ω → ℝ) (N : ℕ),
      (∀ j < N, Measurable[G j] (Λ j)) →
      (∀ j < N, ∀ᵐ ω ∂Q, Λ j ω ≤ K) →
      (∀ j < N, ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂Q,
        Q[{v | Λ j v < -u}.indicator (fun _ => (1 : ℝ)) | G (j + 1)] ω ≤ Real.exp (-u)) →
      1 - δ / 3 ≤ Q.real {ω | ∀ k < N, ∀ i ≤ k,
        -(ε * ((k : ℝ) + 1) + C) ≤
          segment (fun j => centered Q (G (j + 1)) (Λ j)) i (k + 1 - i) ω} := by
  let B := momentBound K
  have hB : 0 < B := by dsimp [B, momentBound]; positivity
  let tilt := min (1 / 2 : ℝ) (ε / (4 * B))
  have htilt : 0 < tilt := lt_min (by norm_num) (by positivity)
  have htilt' : tilt ≤ 1 / 2 := min_le_left _ _
  have htilt'' : tilt * (4 * B) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (min_le_right _ _)
  let a := 2 * B * tilt ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsmall : a ≤ tilt * ε / 2 := by
    have h := mul_le_mul_of_nonneg_left htilt'' htilt.le
    dsimp [a]
    nlinarith only [h]
  obtain ⟨C, hC, hunion⟩ := exists_fixed_tilt_segment_bound htilt hε hδ ha hsmall
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ Q _ G hG hGΩ Λ N hΛ hupper htail
  let X j := centered Q (G (j + 1)) (Λ j)
  have hX (j : ℕ) (hj : j < N) : Measurable[G j] (X j) :=
    (hΛ j hj).sub (stronglyMeasurable_condExp.mono (hG (Nat.le_succ j))).measurable
  have hstep (j : ℕ) (hj : j < N) :
      Integrable (fun ω => Real.exp (-tilt * X j ω)) Q ∧
        (∀ᵐ ω ∂Q, Q[fun v => Real.exp (-tilt * X j v) | G (j + 1)] ω ≤ Real.exp a) := by
    have hm := hGΩ (j + 1)
    obtain ⟨hXi, _, hM, hmoment⟩ := conditional_centered_moment hm
      ((hΛ j hj).mono (hGΩ j) le_rfl) hK (hupper j hj) (htail j hj)
    exact conditional_small_tilt hm hXi htilt.le htilt' hM hmoment
  have hbad := hunion Q G hG hGΩ X N hX (fun j hj => (hstep j hj).1) (fun j hj => (hstep j hj).2)
  have hmBad : MeasurableSet[mΩ] (badSegments X N ε C) := by
    refine MeasurableSet.biUnion (Finset.finite_toSet _).countable fun k hk => ?_
    refine MeasurableSet.biUnion (Finset.finite_toSet _).countable fun i hi => ?_
    apply measurableSet_lt ?_ measurable_const
    refine Finset.measurable_fun_sum _ fun j hj => ?_
    have hkN := Finset.mem_range.mp hk
    have hik := Finset.mem_range.mp hi
    have hjk := Finset.mem_range.mp hj
    exact (hX _ (by omega)).mono (hGΩ _) le_rfl
  have hgood :
      (badSegments X N ε C)ᶜ = {ω | ∀ k < N, ∀ i ≤ k,
        -(ε * ((k : ℝ) + 1) + C) ≤ segment X i (k + 1 - i) ω} := by
    ext ω
    simp [badSegments, Nat.lt_succ_iff]
  change 1 - δ / 3 ≤ Q.real {ω | ∀ k < N, ∀ i ≤ k,
    -(ε * ((k : ℝ) + 1) + C) ≤ segment X i (k + 1 - i) ω}
  rw [← hgood, measureReal_compl hmBad, measureReal_univ_eq_one]
  exact sub_le_sub_left hbad 1

end SBM.SelectionConcentration
