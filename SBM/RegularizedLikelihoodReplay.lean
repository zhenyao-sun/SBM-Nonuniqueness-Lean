import SBM.RegularizedSourceShift
import SBM.RegularizedReplayUniqueness

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 950000 in
/-- Under the one-interval source likelihood, the actual unforced tent
field agrees at every fixed site with the stopped replay constructed
using the shifted white noise and its own bump coordinate. -/
theorem WhiteNoise.exists_regularized_likelihood_replay (W : WhiteNoise F)
    {s m D e η : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (hD : 0 < D) (he : |e| = 1) (hη : 0 < η)
    (x : ℝ) {w : ℝ → ℝ} (hw : Measurable w) (hwi : Integrable w)
    (hunit : (∫ y, w y ^ 2) = 1) {R : ℝ} (hR : 0 ≤ R) (hwb : ∀ y, |w y| ≤ R)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ}
    (hU : ∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ t > 0, ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t y ∧
      ∀ᵐ ω ∂P, u ω t y = heatFlow tent t y + W.walshIntegral.integral g ω) :
    ∃ (G : Ω → ℝ → ℝ) (Y : ℝ → Ω → ℝ) (L : Ω → ℝ) (k : PredictableL2 F)
      (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
      (hQ : IsProbabilityMeasure (likelihoodMeasure P L))
      (W' : WhiteNoise (F.ofLikelihood hLm hLpos)),
    letI := hQ
    let F' := F.ofLikelihood hLm hLpos
    let τ (ω : Ω) := sourceStopTime m s D (fun t => Y t ω) (G ω)
    let a := e * tilt D / Real.sqrt m
    let b := sourceBump m x w
    let d : BoundedPredictableField F' := BoundedPredictableField.freeHeat tent
      continuous_tent.measurable (R := 1) (fun y => by
        rw [abs_of_nonneg (tent_nonneg y)]
        exact tent_le_one y)
    (L =ᵐ[P] fun ω => denominator e (tilt D) (Real.sqrt m) (Y (τ ω) ω)) ∧
    (∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator) ∧
    ∃ (g : PredictableL2 F') (B C : ℝ → Ω → ℝ) (v : Field Ω)
      (H : Ω → ℝ → ℝ) (τ' : Ω → ℝ),
      (g.val = fun z => spatialWeightIntegrand b s (s + m) z.2) ∧
      (∀ t, B t =ᵐ[likelihoodMeasure P L] W'.walshProcess g t) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧
      IsStoppingTime F'.filtration τ' ∧
      (∀ᵐ ω ∂likelihoodMeasure P L, τ' ω = sourceStopTime m s D (fun t => C t ω) (H ω)) ∧
      (∀ᵐ ω ∂likelihoodMeasure P L, τ ω = τ' ω) ∧
      (∀ t > 0, t ≤ s + m → ∀ y, (fun ω => u ω t y) =ᵐ[likelihoodMeasure P L] fun ω => v ω t y) ∧
      ∀ t > 0, ∀ y, ControlledMildAt W' η d
        (stopControl τ' (clippedTiltControl s (s + m) a C b)) v t y := by
  obtain ⟨G, Y, L, k, hLm, hLpos, hQ, W', hG, hGi, hYm, hYc, _, hLb, _, hτ, hLterm,
    _, _, hkfit, hW, ⟨g, hg, B, hBm, hBc, hBe, hYeq⟩, hmild'⟩ :=
    W.exists_regularized_mild_sourceShift hs hm hD he hη x hw hwi hunit u
      (fun _ => heatFlow tent) hu hU hmild
  let Q := likelihoodMeasure P L
  let F' := F.ofLikelihood hLm hLpos
  letI : IsProbabilityMeasure Q := hQ
  let τ (ω : Ω) := sourceStopTime m s D (fun t => Y t ω) (G ω)
  let a := e * tilt D / Real.sqrt m
  let b := sourceBump m x w
  let d : BoundedPredictableField F' := BoundedPredictableField.freeHeat tent
    continuous_tent.measurable (R := 1) (fun y => by
      rw [abs_of_nonneg (tent_nonneg y)]
      exact tent_le_one y)
  let c := stopControl τ (clippedTiltControl s (s + m) a Y b)
  have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hτs (ω : Ω) : τ ω ∈ Icc s (s + m) :=
    (clampedFirstHit_spec hsT (fun _ h => h.1)).1
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hbm : Measurable b := by
    unfold b sourceBump
    exact (hw.comp (by fun_prop)).const_mul _
  have hbi : Integrable b := by
    have ha := (Real.sqrt_pos.mpr hm).ne'
    have hi : Integrable (fun y => w (y / Real.sqrt m)) := by
      simpa only [div_eq_inv_mul] using hwi.comp_mul_left' (inv_ne_zero ha)
    exact (hi.comp_sub_right x).const_mul _
  let R' : ℝ := m ^ (-(1 / 4 : ℝ)) * R
  have hR' : 0 ≤ R' := mul_nonneg (Real.rpow_nonneg hm.le _) hR
  have hbb (y : ℝ) : |b y| ≤ R' := by
    rw [show b y = m ^ (-(1 / 4 : ℝ)) * w ((y - x) / Real.sqrt m) from rfl,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg hm.le _)]
    exact mul_le_mul_of_nonneg_left (hwb _) (Real.rpow_nonneg hm.le _)
  obtain ⟨_, C, _, v, _, H, τ', hτ', hτ's, hCc, hHi, hcm, hCeq,
    _, _, _, hτ'H, hH, hv, _, hV, _, hVm⟩ :=
    W'.exists_regularized_stoppedTiltReplay_withCoordinate hη hs hm D a d hbm hbi hR' hbb B hBm hBc
  have hUQ (p : SpaceTime) (hp : p.1 ≤ s + m) :
      Integrable (fun ω => u ω p.1 p.2 ^ 2) Q ∧
        (∫ ω, u ω p.1 p.2 ^ 2 ∂Q) ≤ (3 / 2) * M := by
    have hdom : Q ≤ ENNReal.ofReal (3 / 2) • P := likelihoodMeasure_le_smul hLb
    have hi := (hU p hp).1
    have hi' : Integrable (fun ω => u ω p.1 p.2 ^ 2) (ENNReal.ofReal (3 / 2) • P) :=
      (integrable_smul_measure (by norm_num) ENNReal.ofReal_ne_top).mpr hi
    refine ⟨hi'.mono_measure hdom, ?_⟩
    refine (integral_mono_measure hdom (ae_of_all _ fun _ => sq_nonneg _) hi').trans ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2),
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hU p hp).2 (by norm_num)
  obtain ⟨N, _, hVN⟩ := hV (s + m)
  have hUm (t : ℝ) (ht : 0 < t) (_ : t ≤ s + m) (y : ℝ) :
      ControlledMildAt W' η d c u t y := by
    obtain ⟨g, hg, huEq⟩ := hmild' t ht y
    refine ⟨g, hg, ?_⟩
    filter_upwards [huEq, hkfit.filter_mono hQP.ae_le] with ω hEq hfit
    have hdrift : driftConvolution (regularizedDriftSource η (fun ω r y => k.val (ω, r, y)) u) ω t y =
        driftConvolution (regularizedDriftSource η c u) ω t y := by
      apply integral_congr_ae
      exact hfit.mono fun p hp => by
        change k.val (ω, p) = c ω p.1 p.2 at hp
        simp only [regularizedDriftSource, hp]
    simpa only [d, BoundedPredictableField.freeHeat, if_pos ht.le, ← hdrift] using hEq
  have hYeq' : ∀ᵐ ω ∂Q, ∀ t ∈ Icc s (τ ω),
      Y t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (Y r ω) := by
    filter_upwards [hYeq] with ω hω t ht
    have h : Y t ω = B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω) :=
      hω t ⟨ht.1, ht.2.trans (hτs ω).2⟩
    simpa only [min_eq_left ht.2] using h
  have hGQ : ∀ᵐ ω ∂Q, ∀ r, G ω r = ∫ y, b y * regularizedCoeff η (u ω r y) :=
    hG.filter_mono hQP.ae_le
  obtain ⟨hτeq, hveq⟩ := W'.regularized_replay_ae_eq hη hs hm D a d hR' hbb
    (fun ω => (hYc ω).continuousOn) hCc hGi hHi hGQ hH hτs hτ's (ae_of_all _ fun _ => rfl) hτ'H
    hτ hτ' hYeq' (ae_of_all _ hCeq) hcm hu hv hUQ hVN hUm (fun t ht _ y => hVm t ht y)
  exact ⟨G, Y, L, k, hLm, hLpos, hQ, W', hLterm, hW, g, B, C, v, H, τ', hg, hBe, hBc,
    hτ', hτ'H, hτeq, hveq, hVm⟩

end SBM
