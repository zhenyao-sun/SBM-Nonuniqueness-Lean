import SBM.RegularizedRandomSourceShift
import SBM.RegularizedReplayUniqueness
import SBM.RandomSourceSignMixture

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1200000 in
/-- Each actual stopped likelihood at a random proposal gives the
regularized replay on its own shifted white noise. The replay recovers
the actual stopping time and field through the end of the interval. -/
theorem WhiteNoise.randomCenter_likelihood_replay (W : WhiteNoise F)
    {η s m D e R Rw RX : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hm : 0 < m)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hXb : ∀ ω, |X ω| ≤ RX)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hL : LipschitzWith Lw w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ} (hU : ∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hum : ∀ t > 0, ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t y ∧
      ∀ᵐ ω ∂P, u ω t y = heatFlow tent t y + W.walshIntegral.integral g ω)
    (Y : ℝ → Ω → ℝ) (G : Ω → ℝ → ℝ)
    (hYm : ∀ t ≥ 0, Measurable[F.filtration t] (Y t))
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess
      (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right hm.le) hm hX
        hL.continuous.measurable hunit) t)
    (hGi : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (hG : ∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, sourceBump m (X ω) w y * regularizedCoeff η (u ω r y))
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ)
    (hτspec : ∀ ω, τ ω = sourceStopTime m s D (fun t => Y t ω) (G ω))
    {L : Ω → ℝ} (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    [IsProbabilityMeasure (likelihoodMeasure P L)]
    (hLb : ∀ᵐ ω ∂P, L ω ≤ 3 / 2)
    (k : PredictableL2 F) (W' : WhiteNoise (F.ofLikelihood hLm hLpos))
    (hW : ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator)
    (hk : ∀ r ∈ Ioc (0 : ℝ) (s + m), ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) =
        ((e * tilt D / Real.sqrt m) /
          max (1 / 2) (denominator e (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω))) *
        (if r ∈ Ioc s (s + m) ∧ r ≤ τ ω then sourceBump m (X ω) w y else 0))
    (hzero : ∀ z, z.2.1 ∉ Ioc 0 (s + m) → k.val z = 0) :
    let Q := likelihoodMeasure P L
    let F' := F.ofLikelihood hLm hLpos
    let a := e * tilt D / Real.sqrt m
    let d' : BoundedPredictableField F' := BoundedPredictableField.freeHeat tent
      continuous_tent.measurable (R := 1) (fun y => by
        rw [abs_of_nonneg (tent_nonneg y)]
        exact tent_le_one y)
    ∃ (v b : Field Ω) (τ' : Ω → ℝ) (B C : ℝ → Ω → ℝ) (H : Ω → ℝ → ℝ),
      IsStoppingTime F'.filtration τ' ∧
      (∀ᵐ ω ∂Q, τ' ω = sourceStopTime m s D (fun t => C t ω) (H ω)) ∧
      (τ =ᵐ[Q] τ') ∧
      (∀ t, B t =ᵐ[Q] W'.walshProcess
        (PredictableL2.ofStartMeasurableBump (F := F') hs (le_add_of_nonneg_right hm.le) hm hX
          hL.continuous.measurable hunit) t) ∧
      (∀ t > 0, t ≤ s + m → ∀ y, ∀ᵐ ω ∂Q, u ω t y = v ω t y) ∧
      (∀ ω r y, b ω r y = if r ∈ Ioc s (s + m) ∧ r ≤ τ' ω then
        clippedTiltDrift a (C r ω) * sourceBump m (X ω) w y else 0) ∧
      ∀ t > 0, ∀ y, ControlledMildAt W' η d' b v t y := by
  intro Q F' a d'
  let T := s + m
  have hsT : s ≤ T := le_add_of_nonneg_right hm.le
  let b₁ (ω : Ω) := sourceBump m (X ω) w
  let g := PredictableL2.ofStartMeasurableBump (F := F) hs hsT hm hX hL.continuous.measurable hunit
  let g' := PredictableL2.ofStartMeasurableBump (F := F') hs hsT hm hX hL.continuous.measurable hunit
  have hτb (ω : Ω) : τ ω ∈ Icc s T := by
    rw [hτspec]
    exact (clampedFirstHit_spec hsT (fun _ h => h.1)).1
  obtain ⟨E, hEm, _, hE, hEnv⟩ := exists_randomCenter_bump_envelope hm hXb hw₀ hRw hwb
  have hb₁unit (ω : Ω) : (∫ y, b₁ ω y ^ 2) = 1 :=
    (SelectionBrownianSource.integral_sourceBump_sq hm (X ω) w).trans hunit
  have hk' (r : ℝ) (hr : r ∈ Ioc 0 T) : ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = clippedTiltDrift a (Y (min r (τ ω)) ω) *
        (if r ∈ Ioc s T ∧ r ≤ τ ω then b₁ ω y else 0) := by
    filter_upwards [hk r hr] with ω he y
    rw [he y]
    have hden (z : ℝ) : denominator e (tilt D) (Real.sqrt m) z = 1 + a * z := by
      unfold denominator a
      ring
    rw [hden, ← clippedTiltDrift]
  obtain ⟨_, ⟨gQ, hgQ, B, _, hBc, hBe, hYE⟩, hshift⟩ :=
    W.randomWeight_sourceShift hLm hLpos hLb k W' hW hs hsT b₁ hb₁unit hE hEm hEnv
      g rfl Y hYm hYc hYe τ hτ (fun ω => (hτb ω).1) hzero hk' η u (fun _ => heatFlow tent) hum
  obtain ⟨B', C, C', _, v, b, _, H, τ', hB'c, _, hB'e, hCc, hCe, hHi, hτ'H,
    _, hτ', hτ'b, _, _, hCC', hH, hb', hbm, hv, hV, _, hVm⟩ :=
    W'.exists_randomCenter_stoppedReplay (a := a) (D := D) hη hs hm d'
      (fun _ _ _ => 0) measurable_const le_rfl (fun _ _ _ => by simp) hX hXb
      hL hR hw₀ hunit hRw hwb
  have hGQ : ∀ᵐ ω ∂Q, ∀ r, G ω r = ∫ y, b₁ ω y * regularizedCoeff η (u ω r y) :=
    hG.filter_mono (withDensity_absolutelyContinuous _ _ : Q ≪ P).ae_le
  have hUQ (p : SpaceTime) (hp : p.1 ≤ T) :
      Integrable (fun ω => u ω p.1 p.2 ^ 2) Q ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂Q) ≤ (3 / 2) * M := by
    have hdom : Q ≤ ENNReal.ofReal (3 / 2) • P := likelihoodMeasure_le_smul hLb
    have hi := (hU p hp).1
    have hi' : Integrable (fun ω => u ω p.1 p.2 ^ 2) (ENNReal.ofReal (3 / 2) • P) :=
      (integrable_smul_measure (by norm_num) ENNReal.ofReal_ne_top).mpr hi
    refine ⟨hi'.mono_measure hdom, ?_⟩
    refine (integral_mono_measure hdom (ae_of_all _ fun _ => sq_nonneg _) hi').trans ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hU p hp).2 (by norm_num)
  have hgEq : gQ = g' := by
    have he : gQ.val = g'.val := hgQ.trans rfl
    generalize g' = g₀ at he ⊢
    cases gQ
    cases g₀
    cases he
    rfl
  have hBB : ∀ᵐ ω ∂Q, EqOn (fun t => B t ω) (fun t => B' t ω) (Icc s T) := by
    apply ae_eqOn_Icc_of_continuousOn (ae_of_all _ fun ω => (hBc ω).continuousOn)
      (ae_of_all _ fun ω => (hB'c ω).continuousOn)
    intro t _
    rw [hgEq] at hBe
    exact (hBe t).trans (hB'e t).symm
  have hYE' : ∀ᵐ ω ∂Q, ∀ t ∈ Icc s (τ ω),
      Y t ω = B' t ω + ∫ r in s..t, clippedTiltDrift a (Y r ω) := by
    filter_upwards [hYE, hBB] with ω he hB t ht
    have ht' : t ∈ Icc s T := ⟨ht.1, ht.2.trans (hτb ω).2⟩
    have hb : B t ω = B' t ω := hB ht'
    simpa only [hb, min_eq_left ht.2] using he t ht'
  have hbC (ω : Ω) (r y : ℝ) : b ω r y =
      if r ∈ Ioc s T ∧ r ≤ τ' ω then clippedTiltDrift a (C r ω) * b₁ ω y else 0 := by
    rw [hb' ω r y]
    by_cases h : r ∈ Ioc s T ∧ r ≤ τ' ω
    · rw [if_pos h, if_pos h, hCC' ω r ⟨h.1.1.le, h.2⟩]
    · rw [if_neg h, if_neg h]
  let K := m ^ (-(1 / 4 : ℝ)) * Rw
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hm.le _) hRw
  have hKb (ω : Ω) (y : ℝ) : |b₁ ω y| ≤ K := by
    change |m ^ (-(1 / 4 : ℝ)) * w ((y - X ω) / Real.sqrt m)| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hm.le _)]
    exact mul_le_mul_of_nonneg_left (hwb _) (Real.rpow_nonneg hm.le _)
  obtain ⟨N, _, hVN⟩ := hV T
  have hVm' (t : ℝ) (ht : 0 < t) (y : ℝ) : ControlledMildAt W' η d' b v t y := by
    simpa only [zero_add] using hVm t ht y
  have h := W'.regularized_randomWeight_replay_ae_eq hη hs hm D a d' (fun _ _ _ => 0)
    (R₀ := 0) le_rfl (fun _ _ _ => by simp) hK hKb (B := B')
    (fun ω => (hYc ω).continuousOn) hCc hGi hHi hGQ hH hτb hτ'b (ae_of_all _ hτspec) hτ'H
  dsimp only at h
  simp only [zero_add] at h
  have hbc : b = fun ω r y => if r ∈ Ioc s T ∧ r ≤ τ' ω then
      clippedTiltDrift a (C r ω) * b₁ ω y else 0 :=
    funext fun ω => funext fun r => funext fun y => hbC ω r y
  obtain ⟨hτeq, hfield⟩ := h hτ hτ' hYE'
    (ae_of_all _ fun ω t ht => hCe ω t ⟨ht.1, ht.2.trans (hτ'b ω).2⟩)
    (by simpa only [hbC] using hbm) hu hv hUQ hVN (fun t ht _ y => by
      simpa only [ControlledMildAt, d', BoundedPredictableField.freeHeat, if_pos ht.le] using hshift t ht y)
    (fun t ht _ y => hbc ▸ hVm' t ht y)
  exact ⟨v, b, τ', B', C, H, hτ', hτ'H, hτeq, hB'e, hfield, hbC, hVm'⟩

end SBM
