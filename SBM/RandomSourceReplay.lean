import SBM.RandomSourceBrownian
import SBM.RegularizedStoppedTiltReplay
import SBM.StoppedOccupationAgreement

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Classical
open SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [MeasurableSpace Ω] in
/-- A bounded family of translated compact source bumps admits
one integrable bounded spatial envelope. -/
theorem exists_randomCenter_bump_envelope {m R RX Rw : ℝ} (hm : 0 < m)
    {X : Ω → ℝ} (hXb : ∀ ω, |X ω| ≤ RX) {w : ℝ → ℝ}
    (hw₀ : ∀ y, R < |y| → w y = 0) (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) :
    ∃ E : ℝ → ℝ, Measurable E ∧ Integrable E ∧ MemLp E 2 volume ∧
      ∀ ω y, |sourceBump m (X ω) w y| ≤ |E y| := by
  let K := m ^ (-(1 / 4 : ℝ)) * Rw
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hm.le _) hRw
  have hKbound (ω : Ω) (y : ℝ) : |sourceBump m (X ω) w y| ≤ K := by
    rw [sourceBump, abs_mul, abs_of_nonneg (Real.rpow_nonneg hm.le _)]
    exact mul_le_mul_of_nonneg_left (hwb _) (Real.rpow_nonneg hm.le _)
  let S := Icc (-(RX + Real.sqrt m * R)) (RX + Real.sqrt m * R)
  let E := S.indicator (fun _ => K)
  have hE : Integrable E := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by dsimp [S]; simp))
  have henv (ω : Ω) (y : ℝ) : |sourceBump m (X ω) w y| ≤ |E y| := by
    by_cases hy : y ∈ S
    · rw [show E y = K from indicator_of_mem hy _, abs_of_nonneg hK]
      exact hKbound ω y
    · have hfar : RX + Real.sqrt m * R < |y| := by
        apply lt_of_not_ge
        intro h
        exact hy (abs_le.mp h)
      have htriangle := abs_sub_le y (X ω) 0
      simp only [sub_zero] at htriangle
      have hd : Real.sqrt m * R < |y - X ω| := by linarith [hXb ω]
      have hf : R < |(y - X ω) / Real.sqrt m| := by
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), lt_div_iff₀ (Real.sqrt_pos.mpr hm),
          mul_comm]
        exact hd
      change |m ^ (-(1 / 4 : ℝ)) * w ((y - X ω) / Real.sqrt m)| ≤ |E y|
      rw [hw₀ _ hf, mul_zero, abs_zero]
      exact abs_nonneg _
  have hE₂ : MemLp E 2 volume := by
    have hfin : volume S ≠ ∞ := by dsimp [S]; simp
    exact memLp_indicator_const 2 measurableSet_Icc K (Or.inr hfin)
  exact ⟨E, measurable_const.indicator measurableSet_Icc, hE, hE₂, henv⟩

set_option maxHeartbeats 1000000 in
/-- A local source centered at a bounded start-measurable proposal can
be added to a supplied predictable control on the original noise.
Stopping the added source preserves the preceding controlled evolution. -/
theorem WhiteNoise.exists_selectedCenter_stoppedReplay (W : WhiteNoise F)
    {η s m D a R Rw RX R₀ : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hm : 0 < m)
    (d : BoundedPredictableField F) (b₀ : Field Ω)
    (hb₀m : Measurable[F.predictable] (fun z : Ω × SpaceTime => b₀ z.1 z.2.1 z.2.2))
    (hR₀ : 0 ≤ R₀) (hb₀ : ∀ ω t y, |b₀ ω t y| ≤ R₀)
    {A : Set Ω} (hA : MeasurableSet[F.filtration s] A)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hXb : ∀ ω, |X ω| ≤ RX)
    {w : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) :
    ∃ (B C C' : ℝ → Ω → ℝ) (u v b : Field Ω) (G H : Ω → ℝ → ℝ) (τ : Ω → ℝ),
      (∀ ω, Continuous (fun t => B t ω)) ∧ B s =ᵐ[P] 0 ∧
      (∀ t, B t =ᵐ[P] W.walshProcess
        (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right hm.le) hm hX
          hL.continuous.measurable hunit) t) ∧
      (∀ ω, ContinuousOn (fun t => C t ω) (Icc s (s + m))) ∧
      (∀ ω t, t ∈ Icc s (s + m) → C t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C r ω)) ∧
      (∀ ω, IntervalIntegrable (H ω) volume s (s + m)) ∧
      (∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C t ω) (H ω)) ∧
      (∀ r ∈ Icc s (s + m), ∀ t ∈ Icc s (s + m), r ≤ t →
        HasLaw (B t - B r) (gaussianReal 0 (t - r).toNNReal) P ∧
        Indep ((borel ℝ).comap (B t - B r)) (F.filtration r) P) ∧
      IsStoppingTime F.filtration τ ∧ (∀ ω, τ ω ∈ Icc s (s + m)) ∧
      (∀ ω, τ ω = sourceStopTime m s D (fun t => C t ω) (G ω)) ∧
      (∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C' t ω) (H ω)) ∧
      (∀ ω t, t ∈ Icc s (τ ω) → C' t ω = C t ω) ∧
      (∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, sourceBump m (X ω) w y * regularizedCoeff η (v ω r y)) ∧
      (∀ ω t y, b ω t y = if ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω then
        clippedTiltDrift a (C' t ω) * sourceBump m (X ω) w y else 0) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) ∧
      (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
        Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      (∀ t > 0, t ≤ s + m → ∀ y, ∀ᵐ ω ∂P, t ≤ τ ω → u ω t y = v ω t y) ∧
      ∀ t > 0, ∀ y, ControlledMildAt W η d (fun ω t y => b₀ ω t y + b ω t y) v t y := by
  let T := s + m
  have hsT : s ≤ T := le_add_of_nonneg_right hm.le
  obtain ⟨B, hBm, hBc, hB₀, hBe, hBinc⟩ :=
    W.exists_startMeasurable_bumpBrownian hs hsT hm hR hX hL hw₀ hunit
  obtain ⟨C, hCc, hCm, hCe⟩ :=
    exists_adapted_clippedTiltCoordinate F.filtration hsT B (fun ω => (hBc ω).continuousOn)
      (fun t ht => hBm t (hs.trans ht.1)) a
  let w' (ω : Ω) := sourceBump m (X ω) w
  have hw'm : Measurable[(F.filtration s).prod inferInstance] (uncurry w') := by
    letI : MeasurableSpace Ω := F.filtration s
    change Measurable (fun z : Ω × ℝ =>
      m ^ (-(1 / 4 : ℝ)) * w ((z.2 - X z.1) / Real.sqrt m))
    exact (hL.continuous.measurable.comp ((measurable_snd.sub (hX.comp measurable_fst)).div_const _)).const_mul _
  let K := m ^ (-(1 / 4 : ℝ)) * Rw
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hm.le _) hRw
  have hw'b (ω : Ω) (y : ℝ) : |w' ω y| ≤ K := by
    change |m ^ (-(1 / 4 : ℝ)) * w ((y - X ω) / Real.sqrt m)| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hm.le _)]
    exact mul_le_mul_of_nonneg_left (hwb _) (Real.rpow_nonneg hm.le _)
  obtain ⟨E, _, hE, _, henv⟩ :=
    exists_randomCenter_bump_envelope hm hXb hw₀ hRw hwb
  let g := PredictableL2.ofStartMeasurableBump hs hsT hm hX hL.continuous.measurable hunit
  let gA := g.restrict (futureEvent A s) (F.predictable_futureEvent A s hs hA)
  let bC (ω : Ω) (t y : ℝ) := if ω ∈ A ∧ t ∈ Ioc s T then
    clippedTiltDrift a (C t ω) * w' ω y else 0
  have hbCm : Measurable[F.predictable] (fun z : Ω × SpaceTime => bC z.1 z.2.1 z.2.2) := by
    have hf := F.predictable_continuousControl hs (fun t ω => clippedTiltDrift a (C t ω))
      (fun _ => (1 : ℝ))
      (fun t ht => (lipschitz_clippedTiltDrift a).continuous.measurable.comp (hCm t ht))
      (fun ω => (lipschitz_clippedTiltDrift a).continuous.comp_continuousOn (hCc ω)) measurable_const
    convert hf.mul gA.predictable using 1
    funext z
    have he : gA.val z = (futureEvent A s).indicator
        (fun p => spatialWeightIntegrand (w' p.1) s T p.2) z := rfl
    by_cases h : z.2.1 ∈ Ioc s T
    · by_cases hA' : z.1 ∈ A
      · have hfut : z ∈ futureEvent A s := ⟨hA', h.1, mem_univ _⟩
        have haccept : z.1 ∈ A ∧ z.2.1 ∈ Ioc s T := ⟨hA', h⟩
        simp only [bC, he, spatialWeightIntegrand, if_pos h, if_pos haccept,
          indicator_of_mem hfut, indicator_of_mem h, mul_one]
      · have hfut : z ∉ futureEvent A s := fun h => hA' h.1
        have hno : ¬(z.1 ∈ A ∧ z.2.1 ∈ Ioc s T) := fun h => hA' h.1
        simp only [bC, he, if_pos h, if_neg hno, indicator_of_notMem hfut, mul_zero]
    · have hno : ¬(z.1 ∈ A ∧ z.2.1 ∈ Ioc s T) := fun he => h he.2
      simp only [bC, if_neg h, if_neg hno, zero_mul]
  let SBound := (2 * |a|) * K
  have hSB : 0 ≤ SBound := by unfold SBound; positivity
  have hbC (ω : Ω) (t y : ℝ) : |bC ω t y| ≤ SBound := by
    by_cases h : ω ∈ A ∧ t ∈ Ioc s T
    · simp only [bC, if_pos h, abs_mul]
      exact mul_le_mul (abs_clippedTiltDrift_le a (C t ω)) (hw'b ω y) (abs_nonneg _) (by positivity)
    · simpa only [bC, if_neg h, abs_zero] using hSB
  let b₁ (ω : Ω) (t y : ℝ) := b₀ ω t y + bC ω t y
  obtain ⟨u, hu, _, hUs, hUm⟩ := W.exists_global_controlled_regularized hη d b₁ (hb₀m.add hbCm)
    (add_nonneg hR₀ hSB) (fun ω t y => (abs_add_le _ _).trans (add_le_add (hb₀ ω t y) (hbC ω t y)))
  obtain ⟨Mu, _, hU⟩ := hUs T
  obtain ⟨G, hG, hGm, hGi⟩ := F.exists_randomWeight_occupationRate hs hsT u hu hU hη hw'm hE henv
  let τ (ω : Ω) := sourceStopTime m s D (fun t => C t ω) (G ω)
  have hτ : IsStoppingTime F.filtration τ :=
    isStoppingTime_sourceStopTime F.filtration hm hCm hCc hGm hGi
  have hτs (ω : Ω) : τ ω ∈ Icc s T := (clampedFirstHit_spec hsT (fun _ h => h.1)).1
  have hτ₀ (ω : Ω) : 0 ≤ τ ω := hs.trans (hτs ω).1
  let b := stopControl τ bC
  let c (ω : Ω) (t y : ℝ) := b₀ ω t y + b ω t y
  have hbm := F.predictable_stopControl hτ hτ₀ bC hbCm
  have hcm := hb₀m.add hbm
  have hb (ω : Ω) (t y : ℝ) : |b ω t y| ≤ SBound := by
    change |if t ≤ τ ω then bC ω t y else 0| ≤ _
    split
    · exact hbC ω t y
    · simpa only [abs_zero] using hSB
  have hcb (ω : Ω) (t y : ℝ) : |c ω t y| ≤ R₀ + SBound :=
    (abs_add_le _ _).trans (add_le_add (hb₀ ω t y) (hb ω t y))
  obtain ⟨v, hv, _, hVs, hVm⟩ := W.exists_global_controlled_regularized hη d c hcm
    (add_nonneg hR₀ hSB) hcb
  obtain ⟨Mv, _, hV⟩ := hVs T
  obtain ⟨H, hH, _, hHi⟩ := F.exists_randomWeight_occupationRate hs hsT v hv hV hη hw'm hE henv
  have hbc (ω : Ω) (t y : ℝ) (ht : t ≤ τ ω) : b₁ ω t y = c ω t y := by
    simp only [b₁, c, b, stopControl, if_pos ht]
  have hAgree := W.regularized_ae_agrees_throughStoppingTime hτ hτ₀ hη d b₁ c u v hbc hcm
    (add_nonneg hR₀ hSB) hcb hu hv (hs.trans hsT) hU hV (fun t ht _ y => hUm t ht y)
    (fun t ht _ y => hVm t ht y)
  have hPrim := F.occupationPrimitive_ae_eq_throughStoppingTime_randomWeight hτ hτ₀ hs
    (fun ω => (hτs ω).2) hu hv hAgree η w' hG hH
  let C' (t : ℝ) (ω : Ω) := B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift a (C r ω)
  have hCC (ω : Ω) (t : ℝ) (ht : t ∈ Icc s (τ ω)) : C' t ω = C t ω := by
    change B t ω + (∫ r in s..min t (τ ω), clippedTiltDrift a (C r ω)) = C t ω
    rw [min_eq_left ht.2]
    exact (hCe ω t ⟨ht.1, ht.2.trans (hτs ω).2⟩).symm
  have hτ' : ∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C' t ω) (H ω) := by
    filter_upwards [hPrim] with ω hω
    exact (sourceStopTime_congr_through hm (hCc ω) (hGi ω)
      (fun t ht => ⟨(hCC ω t ht).symm, hω t ht⟩)).symm
  have hbf (ω : Ω) (t y : ℝ) :
      b ω t y = if ω ∈ A ∧ t ∈ Ioc s T ∧ t ≤ τ ω then
        clippedTiltDrift a (C' t ω) * w' ω y else 0 := by
    by_cases ht : t ≤ τ ω
    · by_cases h₁ : ω ∈ A ∧ t ∈ Ioc s T
      · have hboth : ω ∈ A ∧ t ∈ Ioc s T ∧ t ≤ τ ω := ⟨h₁.1, h₁.2, ht⟩
        rw [if_pos hboth, hCC ω t ⟨h₁.2.1.le, ht⟩]
        simp only [b, stopControl, if_pos ht, bC, if_pos h₁]
      · have hboth : ¬(ω ∈ A ∧ t ∈ Ioc s T ∧ t ≤ τ ω) := fun h => h₁ ⟨h.1, h.2.1⟩
        simp only [b, stopControl, if_pos ht, bC, if_neg h₁, if_neg hboth]
    · have hboth : ¬(ω ∈ A ∧ t ∈ Ioc s T ∧ t ≤ τ ω) := fun h => ht h.2.2
      simp only [b, stopControl, if_neg ht, if_neg hboth]
  have hτH : ∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C t ω) (H ω) := by
    filter_upwards [hPrim] with ω hω
    exact (sourceStopTime_congr_through hm (hCc ω) (hGi ω)
      (fun t ht => ⟨rfl, hω t ht⟩)).symm
  exact ⟨B, C, C', u, v, b, G, H, τ, hBc, hB₀, hBe, hCc, hCe, hHi, hτH,
    fun r hr t ht hrt => (hBinc r hr t ht hrt).2, hτ, hτs, fun _ => rfl, hτ', hCC,
    hH, hbf, hbm, hv, hVs, hAgree, hVm⟩


set_option maxHeartbeats 1000000 in
/-- A local source centered at a bounded start-measurable proposal can
be added to a supplied predictable control on the original noise.
Stopping the added source preserves the preceding controlled evolution. -/
theorem WhiteNoise.exists_randomCenter_stoppedReplay (W : WhiteNoise F)
    {η s m D a R Rw RX R₀ : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hm : 0 < m)
    (d : BoundedPredictableField F) (b₀ : Field Ω)
    (hb₀m : Measurable[F.predictable] (fun z : Ω × SpaceTime => b₀ z.1 z.2.1 z.2.2))
    (hR₀ : 0 ≤ R₀) (hb₀ : ∀ ω t y, |b₀ ω t y| ≤ R₀)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hXb : ∀ ω, |X ω| ≤ RX)
    {w : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw) :
    ∃ (B C C' : ℝ → Ω → ℝ) (u v b : Field Ω) (G H : Ω → ℝ → ℝ) (τ : Ω → ℝ),
      (∀ ω, Continuous (fun t => B t ω)) ∧ B s =ᵐ[P] 0 ∧
      (∀ t, B t =ᵐ[P] W.walshProcess
        (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right hm.le) hm hX
          hL.continuous.measurable hunit) t) ∧
      (∀ ω, ContinuousOn (fun t => C t ω) (Icc s (s + m))) ∧
      (∀ ω t, t ∈ Icc s (s + m) → C t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C r ω)) ∧
      (∀ ω, IntervalIntegrable (H ω) volume s (s + m)) ∧
      (∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C t ω) (H ω)) ∧
      (∀ r ∈ Icc s (s + m), ∀ t ∈ Icc s (s + m), r ≤ t →
        HasLaw (B t - B r) (gaussianReal 0 (t - r).toNNReal) P ∧
        Indep ((borel ℝ).comap (B t - B r)) (F.filtration r) P) ∧
      IsStoppingTime F.filtration τ ∧ (∀ ω, τ ω ∈ Icc s (s + m)) ∧
      (∀ ω, τ ω = sourceStopTime m s D (fun t => C t ω) (G ω)) ∧
      (∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C' t ω) (H ω)) ∧
      (∀ ω t, t ∈ Icc s (τ ω) → C' t ω = C t ω) ∧
      (∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, sourceBump m (X ω) w y * regularizedCoeff η (v ω r y)) ∧
      (∀ ω t y, b ω t y = if t ∈ Ioc s (s + m) ∧ t ≤ τ ω then
        clippedTiltDrift a (C' t ω) * sourceBump m (X ω) w y else 0) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) ∧
      (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
        Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      (∀ t > 0, t ≤ s + m → ∀ y, ∀ᵐ ω ∂P, t ≤ τ ω → u ω t y = v ω t y) ∧
      ∀ t > 0, ∀ y, ControlledMildAt W η d (fun ω t y => b₀ ω t y + b ω t y) v t y := by
  simpa only [mem_univ, true_and] using
    W.exists_selectedCenter_stoppedReplay hη hs hm d b₀ hb₀m hR₀ hb₀
      (A := univ) MeasurableSet.univ hX hXb hL hR hw₀ hunit hRw hwb

end SBM
