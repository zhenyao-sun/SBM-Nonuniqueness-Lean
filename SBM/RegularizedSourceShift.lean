import SBM.RegularizedLikelihoodMild
import SBM.RegularizedSourceLikelihood
import SBM.SourceLikelihoodWhiteNoise
import SBM.WalshRowEnergy
import SBM.ShiftedSourceCoordinate
import SBM.RegularizedTiltPair
import SBM.RegularizedStoppedControl

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

open SelectionSignedSourceMass SelectionSourceBudget

set_option maxHeartbeats 650000 in
/-- The actual predictable regularized field supplies the stopping
rate, and under the associated source likelihood it solves the
controlled equation driven by the shifted white noise. -/
theorem WhiteNoise.exists_regularized_mild_sourceShift
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {s m D e η : ℝ}
    (hs : 0 ≤ s) (hm : 0 < m) (hD : 0 < D) (he : |e| = 1) (hη : 0 < η)
    (x : ℝ) {w : ℝ → ℝ} (hw : Measurable w) (hwi : Integrable w)
    (hunit : (∫ y, w y ^ 2) = 1)
    (u d : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ} (hU : ∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ t > 0, ∀ y, ∃ v : PredictableL2 F,
      v.val = regularizedConvolutionIntegrand η u t y ∧
      ∀ᵐ ω ∂P, u ω t y = d ω t y + W.walshIntegral.integral v ω) :
    ∃ G : Ω → ℝ → ℝ, ∃ Y : ℝ → Ω → ℝ, ∃ L : Ω → ℝ,
    ∃ k : PredictableL2 F, ∃ hLm : Measurable L, ∃ hLpos : ∀ᵐ ω ∂P, 0 < L ω,
    ∃ hQ : IsProbabilityMeasure (likelihoodMeasure P L),
    ∃ W' : WhiteNoise (F.ofLikelihood hLm hLpos),
      letI := hQ
      let τ := fun ω => sourceStopTime m s D (fun t => Y t ω) (G ω)
      (∀ᵐ ω ∂P, ∀ t, G ω t = proposalRate m x η (fun p => u ω p.1 p.2) w t) ∧
      (∀ ω, IntervalIntegrable (G ω) volume s (s + m)) ∧
      (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Y s =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, L ω ≤ 3 / 2) ∧
      (∃ g : PredictableL2 F,
        g.val = (fun z => spatialWeightIntegrand (sourceBump m x w) s (s + m) z.2) ∧
        ∀ t, Y t =ᵐ[P] W.walshProcess g t) ∧
      IsStoppingTime F.filtration τ ∧
      (L =ᵐ[P] fun ω => denominator e (tilt D) (Real.sqrt m) (Y (τ ω) ω)) ∧
      (∀ r ∈ Ioc (0 : ℝ) (s + m), ∀ᵐ ω ∂P, ∀ y,
        k.val (ω, r, y) =
          ((e * tilt D / Real.sqrt m) /
            max (1 / 2) (denominator e (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω))) *
            (if r ∈ Ioc s (s + m) ∧ r ≤ τ ω then sourceBump m x w y else 0)) ∧
      (∀ z, z.2.1 ∉ Ioc 0 (s + m) → k.val z = 0) ∧
      (∀ᵐ ω ∂P, ∀ᵐ p ∂intensity,
        k.val (ω, p) = stopControl τ (clippedTiltControl s (s + m)
          (e * tilt D / Real.sqrt m) Y (sourceBump m x w)) ω p.1 p.2) ∧
      (∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator) ∧
      (∃ v : PredictableL2 (F.ofLikelihood hLm hLpos),
        v.val = (fun z => spatialWeightIntegrand (sourceBump m x w) s (s + m) z.2) ∧
        ∃ B : ℝ → Ω → ℝ,
          (∀ t ≥ 0, Measurable[F.filtration t] (B t)) ∧
          (∀ ω, Continuous (fun t => B t ω)) ∧
          (∀ t, B t =ᵐ[likelihoodMeasure P L] W'.walshProcess v t) ∧
          ∀ᵐ ω ∂likelihoodMeasure P L, ∀ t ∈ Icc s (s + m),
            Y t ω = B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift
              (e * tilt D / Real.sqrt m) (Y r ω)) ∧
      ∀ t > 0, ∀ y, ∃ v' : PredictableL2 (F.ofLikelihood hLm hLpos),
        v'.val = regularizedConvolutionIntegrand η u t y ∧
        ∀ᵐ ω ∂likelihoodMeasure P L, u ω t y = d ω t y + W'.walshIntegral.integral v' ω +
          driftConvolution (regularizedDriftSource η (fun ω r z => k.val (ω, r, z)) u) ω t y := by
  obtain ⟨G, Y, L, hG, hGi, hYm, hYc, hY₀, hτ, hLm, hLi, hL₀, hmean, hQ, hLb, hLterm, hcond, g, hg, hYe⟩ :=
    W.exists_regularizedSource_likelihood hs hm hD he hη x hw hwi hunit u hu hU
  let T := s + m
  let τ (ω : Ω) := sourceStopTime m s D (fun t => Y t ω) (G ω)
  let b := sourceBump m x w
  let a := e * tilt D / Real.sqrt m
  have hsT : s ≤ T := le_add_of_nonneg_right hm.le
  have hT := hs.trans hsT
  have hτr (ω : Ω) : τ ω ∈ Icc s T :=
    (clampedFirstHit_spec hsT (fun _ hv => hv.1)).1
  have hLpos : ∀ᵐ ω ∂P, 0 < L ω :=
    hLb.mono fun _ h => (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1
  have hbm : Measurable b := by
    unfold b sourceBump
    exact (hw.comp (by fun_prop)).const_mul _
  have hbu : (∫ y, b y ^ 2) = 1 :=
    (SelectionBrownianSource.integral_sourceBump_sq hm x w).trans hunit
  have hL2 : MemLp b 2 volume := by
    apply (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).mpr
    by_contra hn
    rw [integral_undef hn] at hbu
    exact zero_ne_one hbu
  have hbound (ω : Ω) (r : ℝ) (_ : r ∈ Ioc 0 T) (y : ℝ) : |g.val (ω, r, y)| ≤ |b y| := by
    rw [hg]
    change |spatialWeightIntegrand b s T (r, y)| ≤ |b y|
    by_cases h : r ∈ Ioc s T <;> simp [spatialWeightIntegrand, h]
  obtain ⟨k, hk, hkzero, W', hW⟩ := W.exists_sourceLikelihood_whiteNoise g hτ
    (fun ω => hs.trans (hτr ω).1) Y hYc hYe hT (fun ω => (hτr ω).2)
    hLm hLi hL₀ hmean hLb hLpos hLterm hcond hL2 hbound
  let β (y : ℝ) := (2 * |a|) * b y
  have hβm : Measurable β := hbm.const_mul _
  have hβ : MemLp β 2 volume := hL2.const_mul _
  have hkb (r : ℝ) (hr : r ∈ Ioc 0 T) : ∀ᵐ ω ∂P, ∀ y, |k.val (ω, r, y)| ≤ |β y| := by
    filter_upwards [hk r hr] with ω hω y
    rw [hω]
    unfold β
    by_cases ht : r ≤ τ ω
    · rw [if_pos ht, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |a|)]
      let B := max (1 / 2) (denominator e (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω))
      have hB : 1 / 2 ≤ B := le_max_left _ _
      have hB₀ : 0 < B := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hB
      have hdiv : |a / B| ≤ 2 * |a| := by
        rw [abs_div, abs_of_pos hB₀, div_le_iff₀ hB₀]
        nlinarith [mul_le_mul_of_nonneg_left hB (abs_nonneg a)]
      exact mul_le_mul hdiv (hbound ω r hr y) (abs_nonneg _) (by positivity)
    · rw [if_neg ht, mul_zero, abs_zero]
      exact abs_nonneg _
  let C := Real.sqrt (T * ∫ y, β y ^ 2)
  have hrow := k.rowEnergy_le_of_spatialEnvelope hT hkzero hβm hβ hkb
  have hrow' : ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2 := by
    unfold C
    rw [Real.sq_sqrt (mul_nonneg hT (integral_nonneg fun _ => sq_nonneg _))]
    exact hrow
  have hform : ∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
        k.val (ω, r, y) =
          ((e * tilt D / Real.sqrt m) /
            max (1 / 2) (denominator e (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω))) *
            (if r ∈ Ioc s T ∧ r ≤ τ ω then b y else 0) := by
    intro r hr
    filter_upwards [hk r hr] with ω hω y
    rw [hω, hg]
    let B := a / max (1 / 2) (denominator e (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω))
    change B * (if r ≤ τ ω then spatialWeightIntegrand b s T (r, y) else 0) =
      B * (if r ∈ Ioc s T ∧ r ≤ τ ω then b y else 0)
    congr 1
    by_cases h : r ≤ τ ω <;> by_cases hr' : r ∈ Ioc s T <;>
      simp [h, hr', spatialWeightIntegrand]
  have hfeed : ∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = clippedTiltDrift a (Y (min r (τ ω)) ω) *
        (if r ∈ Ioc s T ∧ r ≤ τ ω then b y else 0) := by
    intro r hr
    filter_upwards [hform r hr] with ω hω y
    rw [hω]
    have hden (z : ℝ) : denominator e (tilt D) (Real.sqrt m) z = 1 + a * z := by
      unfold denominator a
      ring
    rw [hden, ← clippedTiltDrift]
  let c := stopControl τ (clippedTiltControl s T a Y b)
  have hclip : Measurable[F.predictable] (fun z : Ω × SpaceTime =>
      clippedTiltControl s T a Y b z.1 z.2.1 z.2.2) :=
    F.predictable_continuousControl hs (fun r ω => clippedTiltDrift a (Y r ω)) b
      (fun r hr => (lipschitz_clippedTiltDrift a).continuous.measurable.comp
        (hYm r (hs.trans hr.1)))
      (fun ω => ((lipschitz_clippedTiltDrift a).continuous.comp (hYc ω)).continuousOn) hbm
  have hcm : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) :=
    F.predictable_stopControl hτ (fun ω => hs.trans (hτr ω).1) _ hclip
  have hkfit : ∀ᵐ ω ∂P, ∀ᵐ p ∂intensity, k.val (ω, p) = c ω p.1 p.2 := by
    have hmeas : MeasurableSet {z : Ω × SpaceTime | k.val z = c z.1 z.2.1 z.2.2} :=
      measurableSet_eq_fun (k.predictable.mono F.predictable_le le_rfl)
        (hcm.mono F.predictable_le le_rfl)
    apply (Measure.ae_ae_comm hmeas).mpr
    apply ae_of_all
    intro p
    by_cases hp : p.1 ∈ Ioc 0 T
    · filter_upwards [hfeed p.1 hp] with ω hω
      rw [hω p.2]
      by_cases hτp : p.1 ≤ τ ω
      · by_cases hpt : p.1 ∈ Ioc s T
        · have hboth : p.1 ∈ Ioc s T ∧ p.1 ≤ τ ω := ⟨hpt, hτp⟩
          rw [if_pos hboth, min_eq_left hτp]
          change _ = if p.1 ≤ τ ω then clippedTiltControl s T a Y b ω p.1 p.2 else 0
          rw [if_pos hτp, clippedTiltControl, if_pos hpt]
        · have hboth : ¬(p.1 ∈ Ioc s T ∧ p.1 ≤ τ ω) := fun h => hpt h.1
          rw [if_neg hboth, mul_zero]
          change _ = if p.1 ≤ τ ω then clippedTiltControl s T a Y b ω p.1 p.2 else 0
          rw [if_pos hτp, clippedTiltControl, if_neg hpt]
      · have hboth : ¬(p.1 ∈ Ioc s T ∧ p.1 ≤ τ ω) := fun h => hτp h.2
        rw [if_neg hboth, mul_zero]
        change _ = if p.1 ≤ τ ω then clippedTiltControl s T a Y b ω p.1 p.2 else 0
        rw [if_neg hτp]
    · apply ae_of_all
      intro ω
      rw [hkzero (ω, p) hp]
      have hp' : p.1 ∉ Ioc s T := fun h => hp ⟨hs.trans_lt h.1, h.2⟩
      simp [c, stopControl, clippedTiltControl, hp']
  letI := hQ
  refine ⟨G, Y, L, k, hLm, hLpos, hQ, W', hG, hGi, hYm, hYc, hY₀, hLb.mono (fun _ h => h.2), ⟨g, hg, hYe⟩,
    hτ, hLterm, hform, hkzero, hkfit, hW, ?_, ?_⟩
  · let g' := PredictableL2.ofSpatialWeight (F := F.ofLikelihood hLm hLpos) hs hsT hbm hL2
    refine ⟨g', rfl, ?_⟩
    have hgfull : g = PredictableL2.ofSpatialWeight hs hsT hbm hL2 := by
      cases g
      cases hg
      rfl
    have hYe' (t : ℝ) : Y t =ᵐ[P] W.walshProcess
        (PredictableL2.ofSpatialWeight hs hsT hbm hL2) t := by
      rw [← hgfull]
      exact hYe t
    exact W.exists_shiftedSource_coordinate hLm hLpos (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (hLb.mono fun _ h => h.2) k (Real.sqrt_nonneg _) hrow' W' hW hs hsT hbm hL2 hbu
      Y hYc hYm hYe' τ hτ (fun ω => (hτr ω).1) hfeed
  · exact W.regularized_mild_under_likelihood hLm hLpos (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (hLb.mono fun _ h => h.2) k (Real.sqrt_nonneg _) hrow' W' hW η u d hmild

end SBM
