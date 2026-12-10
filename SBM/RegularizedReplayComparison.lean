import SBM.RegularizedSourceClipping
import SBM.RegularizedReplayState

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- On a fixed horizon, the actual replay source has a uniform fourth
moment. Bounded control and sublinear noise reduce it to the field's
second moment. -/
theorem RegularizedReplayState.source_fourth_moments
    {η : ℝ} (hη : 0 ≤ η) {d : BoundedPredictableField F}
    (U : RegularizedReplayState W η d) (T : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ p : SpaceTime, p.1 ≤ T →
      Integrable (fun ω => regularizedDriftSource η U.control U.field ω p.1 p.2 ^ 4) P ∧
      (∫ ω, regularizedDriftSource η U.control U.field ω p.1 p.2 ^ 4 ∂P) ≤ C := by
  obtain ⟨B, hB, hField⟩ := U.moments T
  refine ⟨U.bound ^ 4 * B, by positivity, ?_⟩
  intro p hp
  let b := regularizedDriftSource η U.control U.field
  have hb := (predictable_regularizedDriftSource η U.control U.field U.control_predictable
    U.field_predictable).mono F.predictable_le le_rfl
  have hMeas : Measurable (fun ω => b ω p.1 p.2) :=
    hb.comp (measurable_id.prodMk (measurable_const (a := p)))
  have hPt (ω : Ω) : b ω p.1 p.2 ^ 4 ≤ U.bound ^ 4 * U.field ω p.1 p.2 ^ 2 := by
    have hc : U.control ω p.1 p.2 ^ 4 ≤ U.bound ^ 4 := by
      rw [show U.control ω p.1 p.2 ^ 4 = |U.control ω p.1 p.2| ^ 4 by
        calc
          _ = (U.control ω p.1 p.2 ^ 2) ^ 2 := by ring
          _ = (|U.control ω p.1 p.2| ^ 2) ^ 2 := by rw [sq_abs]
          _ = _ := by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) (U.control_bound ω p.1 p.2) 4
    have hs := pow_le_pow_left₀ (sq_nonneg _)
      (regularizedCoeff_sq_le_abs hη (U.field ω p.1 p.2)) 2
    rw [sq_abs, ← pow_mul] at hs
    simpa only [b, regularizedDriftSource, mul_pow] using
      mul_le_mul hc hs (pow_nonneg (regularizedCoeff_nonneg _ _) _)
        (pow_nonneg U.bound_nonneg _)
  have hd := ((hField p hp).1.const_mul (U.bound ^ 4))
  have hi := hd.mono' (hMeas.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hPt ω)
  refine ⟨hi, (integral_mono hi hd hPt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hField p hp).2 (by positivity)

/-- View the actual controlled replay as an additive-forcing solution
with its realized source, starting from the given deterministic profile. -/
theorem RegularizedReplayState.prescribedMildOn
    {η T : ℝ} {f : ℝ → ℝ} (hf : Measurable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInit : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x) :
    PrescribedRegularizedMildOn W η T f (regularizedDriftSource η U.control U.field) U.field := by
  refine ⟨U.field_predictable, hInit, ?_, ?_⟩
  · obtain ⟨M, hM, hField⟩ := U.moments T
    exact ⟨M, hM, fun t ht x => hField (t, x) ht.2⟩
  · intro t ht x
    obtain ⟨g, hg, hEq⟩ := U.mild t ht.1 x
    refine ⟨g, hg, ?_⟩
    simpa only [BoundedPredictableField.freeHeat, if_pos ht.1.le] using hEq

/-- Construct the continuum solution with a predictable additive source
whose second moments are bounded up to the horizon. -/
theorem WhiteNoise.exists_localPrescribedRegularizedMildOn (W : WhiteNoise F)
    {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b : Field Ω} (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hSq : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => b ω p.1 p.2 ^ 2) P ∧ (∫ ω, b ω p.1 p.2 ^ 2 ∂P) ≤ B) :
    ∃ u : Field Ω, PrescribedRegularizedMildOn W η T f b u := by
  let b' : Field Ω := fun ω t x => if t ∈ Ioc 0 T then b ω t x else 0
  have hCut : MeasurableSet[F.predictable] {p : Ω × SpaceTime | p.2.1 ∈ Ioc 0 T} := by
    convert F.predictable_spaceTime
      (measurableSet_Ioc.prod MeasurableSet.univ : MeasurableSet (Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ))) using 1
    ext p
    simp only [mem_setOf_eq, mem_prod, mem_univ, and_true]
    exact ⟨fun h => ⟨h.1, h⟩, And.right⟩
  have hb' : Measurable[F.predictable] (fun p : Ω × SpaceTime => b' p.1 p.2.1 p.2.2) :=
    by exact Measurable.ite hCut hb measurable_const
  have hSq' (p : SpaceTime) : Integrable (fun ω => b' ω p.1 p.2 ^ 2) P ∧
      (∫ ω, b' ω p.1 p.2 ^ 2 ∂P) ≤ B := by
    by_cases ht : p.1 ∈ Ioc 0 T
    · simpa only [b', if_pos ht] using hSq p ⟨ht.1.le, ht.2⟩
    · simpa only [b', if_neg ht, zero_pow (by decide : 2 ≠ 0), integral_zero] using
        And.intro (integrable_zero Ω ℝ P) hB
  obtain ⟨u, U⟩ := W.exists_prescribedRegularizedMildOn hη hT hf hBf hb' hSq'
  refine ⟨u, U.predictable, U.initial, U.moments, fun t ht x => ?_⟩
  obtain ⟨g, hg, hEq⟩ := U.mild t ht x
  refine ⟨g, hg, hEq.mono fun ω he => ?_⟩
  have hDrift : driftConvolution b' ω t x = driftConvolution b ω t x := by
    unfold driftConvolution
    congr 1
    funext p
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · simp only [b', if_pos (show p.1 ∈ Ioc 0 T from ⟨hp.1, hp.2.le.trans ht.2⟩)]
    · simp [convolutionKernel, hp]
  rwa [hDrift] at he


omit [IsProbabilityMeasure P] in
/-- The maximum of two measurable sources inherits the sum of their fourth-moment bounds. -/
theorem max_source_fourth_moment {b c : Field Ω}
    (hm : Measurable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hn : Measurable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (p : SpaceTime) {B C : ℝ}
    (hB : Integrable (fun ω => b ω p.1 p.2 ^ 4) P ∧ (∫ ω, b ω p.1 p.2 ^ 4 ∂P) ≤ B)
    (hC : Integrable (fun ω => c ω p.1 p.2 ^ 4) P ∧ (∫ ω, c ω p.1 p.2 ^ 4 ∂P) ≤ C) :
    Integrable (fun ω => max (b ω p.1 p.2) (c ω p.1 p.2) ^ 4) P ∧
      (∫ ω, max (b ω p.1 p.2) (c ω p.1 p.2) ^ 4 ∂P) ≤ B + C := by
  have hMeas := (hm.max hn).comp (measurable_id.prodMk (measurable_const (a := p)))
  have hdom : Integrable (fun ω => b ω p.1 p.2 ^ 4 + c ω p.1 p.2 ^ 4) P := hB.1.add hC.1
  have hPt (ω : Ω) : max (b ω p.1 p.2) (c ω p.1 p.2) ^ 4 ≤
      b ω p.1 p.2 ^ 4 + c ω p.1 p.2 ^ 4 := by
    rcases le_total (b ω p.1 p.2) (c ω p.1 p.2) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have hi := hdom.mono' (hMeas.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hPt ω)
  refine ⟨hi, (integral_mono hi hdom hPt).trans ?_⟩
  rw [integral_add hB.1 hC.1]
  exact add_le_add hB.2 hC.2

/-- Realize the upper comparison field by taking the maximum of
two actual predictable sources. It dominates both fields on the same white noise at every observation. -/
theorem PrescribedRegularizedMildOn.exists_source_envelope
    {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b e u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    (V : PrescribedRegularizedMildOn W η T f e v)
    (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    (he : Measurable[F.predictable] (fun p : Ω × SpaceTime => e p.1 p.2.1 p.2.2))
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hFour : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => b ω p.1 p.2 ^ 4) P ∧ (∫ ω, b ω p.1 p.2 ^ 4 ∂P) ≤ B)
    (hFourE : ∀ p : SpaceTime, p.1 ∈ Icc 0 T →
      Integrable (fun ω => e ω p.1 p.2 ^ 4) P ∧ (∫ ω, e ω p.1 p.2 ^ 4 ∂P) ≤ E) :
    ∃ w : Field Ω,
      PrescribedRegularizedMildOn W η T f (fun ω r x => max (b ω r x) (e ω r x)) w ∧
        ∀ t ∈ Icc 0 T, ∀ x, ∀ᵐ ω ∂P, u ω t x ≤ w ω t x ∧ v ω t x ≤ w ω t x := by
  let c : Field Ω := fun ω r x => max (b ω r x) (e ω r x)
  have hc : Measurable[F.predictable] (fun p : Ω × SpaceTime => c p.1 p.2.1 p.2.2) :=
    hb.max he
  have hcM := hc.mono F.predictable_le le_rfl
  have hc₄ (p : SpaceTime) (hp : p.1 ∈ Icc 0 T) := max_source_fourth_moment
    (hb.mono F.predictable_le le_rfl) (he.mono F.predictable_le le_rfl) p (hFour p hp) (hFourE p hp)
  have hc₂ (p : SpaceTime) (hp : p.1 ∈ Icc 0 T) :
      Integrable (fun ω => c ω p.1 p.2 ^ 2) P ∧ (∫ ω, c ω p.1 p.2 ^ 2 ∂P) ≤ 1 + (B + E) := by
    have hpM := hcM.comp (measurable_id.prodMk (measurable_const (a := p)))
    have hd : Integrable (fun ω => 1 + c ω p.1 p.2 ^ 4) P :=
      (integrable_const (1 : ℝ)).add (hc₄ p hp).1
    have hPt (ω : Ω) : c ω p.1 p.2 ^ 2 ≤ 1 + c ω p.1 p.2 ^ 4 := by
      nlinarith [sq_nonneg (c ω p.1 p.2 ^ 2 - 1 / 2)]
    have hi := hd.mono' (hpM.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPt ω)
    refine ⟨hi, (integral_mono hi hd hPt).trans ?_⟩
    rw [integral_add (integrable_const _) (hc₄ p hp).1, integral_const, measureReal_univ_eq_one, one_smul]
    exact add_le_add_left (hc₄ p hp).2 1
  obtain ⟨w, hw⟩ := W.exists_localPrescribedRegularizedMildOn hη hT.le hf.continuous.measurable hBf
    hc (show 0 ≤ 1 + (B + E) by positivity) hc₂
  refine ⟨w, hw, fun t ht x => ?_⟩
  have hUW := hw.compare_sources hη hT hf hf hBf hBf (fun _ => le_rfl) U hc hb (add_nonneg hB hE) hB hc₄ hFour
    (fun ω r x => le_max_left (b ω r x) (e ω r x)) t ht x
  have hVW := hw.compare_sources hη hT hf hf hBf hBf (fun _ => le_rfl) V hc he
    (add_nonneg hB hE) hE hc₄ hFourE (fun ω r x => le_max_right (b ω r x) (e ω r x)) t ht x
  exact hUW.and hVW

/-- Construct the upper comparison field directly from two actual
regularized replay states with the same deterministic initial profile. -/
theorem RegularizedReplayState.exists_source_envelope
    {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf))
    (hU₀ : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hV₀ : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x) :
    ∃ w : Field Ω,
      PrescribedRegularizedMildOn W η T f (fun ω r x =>
        max (regularizedDriftSource η U.control U.field ω r x)
          (regularizedDriftSource η V.control V.field ω r x)) w ∧
        ∀ t ∈ Icc 0 T, ∀ x, ∀ᵐ ω ∂P, U.field ω t x ≤ w ω t x ∧ V.field ω t x ≤ w ω t x := by
  obtain ⟨B, hB, h4U⟩ := U.source_fourth_moments hη.le T
  obtain ⟨C, hC, h4V⟩ := V.source_fourth_moments hη.le T
  exact (U.prescribedMildOn hf.continuous.measurable hBf hU₀).exists_source_envelope
    hη hT hf hBf (V.prescribedMildOn hf.continuous.measurable hBf hV₀)
    (predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable)
    (predictable_regularizedDriftSource η V.control V.field V.control_predictable V.field_predictable)
    hB hC (fun p hp => h4U p hp.2) (fun p hp => h4V p hp.2)

end SBM
