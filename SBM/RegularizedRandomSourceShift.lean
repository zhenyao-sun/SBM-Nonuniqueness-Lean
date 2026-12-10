import SBM.ShiftedSourceCoordinate
import SBM.RegularizedLikelihoodMild
import SBM.WalshRowEnergy
import SBM.RegularizedStoppedControl
import SBM.PredictableContinuousControl
import SBM.RegularizedTiltPair

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 900000 in
/-- The stopped change of noise for a sample-dependent unit bump yields both
the scalar feedback equation and the corresponding controlled mild identity.
The two identities use the same shifted white noise and drift. -/
theorem WhiteNoise.randomWeight_sourceShift (W : WhiteNoise F)
    {L : Ω → ℝ} (hLm : Measurable L) (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    [IsProbabilityMeasure (likelihoodMeasure P L)]
    (hLb : ∀ᵐ ω ∂P, L ω ≤ 3 / 2)
    (k : PredictableL2 F) (W' : WhiteNoise (F.ofLikelihood hLm hLpos))
    (hW : ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator)
    {s T a : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (w : Ω → ℝ → ℝ) (hunit : ∀ ω, (∫ y, w ω y ^ 2) = 1)
    {E : ℝ → ℝ} (hE : MemLp E 2 volume) (hEm : Measurable E)
    (hbound : ∀ ω y, |w ω y| ≤ |E y|)
    (g : PredictableL2 F) (hg : g.val = fun z => spatialWeightIntegrand (w z.1) s T z.2)
    (Y : ℝ → Ω → ℝ) (hYm : ∀ t ≥ 0, Measurable[F.filtration t] (Y t))
    (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτs : ∀ ω, s ≤ τ ω)
    (hzero : ∀ z, z.2.1 ∉ Ioc 0 T → k.val z = 0)
    (hk : ∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
      k.val (ω, r, y) = clippedTiltDrift a (Y (min r (τ ω)) ω) *
        (if r ∈ Ioc s T ∧ r ≤ τ ω then w ω y else 0))
    (η : ℝ) (u d : Field Ω)
    (hmild : ∀ t > 0, ∀ x, ∃ v : PredictableL2 F,
      v.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = d ω t x + W.walshIntegral.integral v ω) :
    let Q := likelihoodMeasure P L
    let c : Field Ω := fun ω r y => if r ∈ Ioc s T ∧ r ≤ τ ω then
      clippedTiltDrift a (Y r ω) * w ω y else 0
    (∀ᵐ ω ∂Q, ∀ᵐ p ∂intensity, k.val (ω, p) = c ω p.1 p.2) ∧
    (∃ v : PredictableL2 (F.ofLikelihood hLm hLpos),
      v.val = g.val ∧ ∃ B : ℝ → Ω → ℝ,
      (∀ t ≥ 0, Measurable[F.filtration t] (B t)) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ t, B t =ᵐ[Q] W'.walshProcess v t) ∧
      ∀ᵐ ω ∂Q, ∀ t ∈ Icc s T,
        Y t ω = B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift a (Y r ω)) ∧
    (∀ t > 0, ∀ x, ∃ v : PredictableL2 (F.ofLikelihood hLm hLpos),
      v.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂Q, u ω t x = d ω t x + W'.walshIntegral.integral v ω +
        driftConvolution (regularizedDriftSource η c u) ω t x) := by
  intro Q c
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  let β (y : ℝ) := (2 * |a|) * E y
  have hβm : Measurable β := hEm.const_mul _
  have hβ : MemLp β 2 volume := hE.const_mul _
  have hkb (r : ℝ) (hr : r ∈ Ioc 0 T) : ∀ᵐ ω ∂P, ∀ y, |k.val (ω, r, y)| ≤ |β y| := by
    filter_upwards [hk r hr] with ω hω y
    rw [hω y]
    by_cases h : r ∈ Ioc s T ∧ r ≤ τ ω
    · rw [if_pos h, abs_mul, show |β y| = (2 * |a|) * |E y| by
        change |(2 * |a|) * E y| = _
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |a|)]]
      exact mul_le_mul (abs_clippedTiltDrift_le a _) (hbound ω y) (abs_nonneg _) (by positivity)
    · rw [if_neg h, mul_zero, abs_zero]
      exact abs_nonneg _
  let C := Real.sqrt (T * ∫ y, β y ^ 2)
  have hT := hs.trans hsT
  have hrow : ∀ᵐ ω ∂P, (∫ p, k.val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2 := by
    unfold C
    rw [Real.sq_sqrt (mul_nonneg hT (integral_nonneg fun _ => sq_nonneg _))]
    exact k.rowEnergy_le_of_spatialEnvelope hT hzero hβm hβ hkb
  have hcm : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) := by
    have hctrl := F.predictable_continuousControl (T := T) hs (fun r ω => clippedTiltDrift a (Y r ω))
      (fun _ => (1 : ℝ))
      (fun r hr => (lipschitz_clippedTiltDrift a).continuous.measurable.comp
        (hYm r (hs.trans hr.1)))
      (fun ω => ((lipschitz_clippedTiltDrift a).continuous.comp (hYc ω)).continuousOn)
      measurable_const
    let b (ω : Ω) (r y : ℝ) := clippedTiltControl s T a Y (fun _ => 1) ω r y * g.val (ω, r, y)
    have hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) :=
      hctrl.mul g.predictable
    have he : c = stopControl τ b := by
      funext ω r y
      change (if r ∈ Ioc s T ∧ r ≤ τ ω then clippedTiltDrift a (Y r ω) * w ω y else 0) = _
      by_cases hτr : r ≤ τ ω
      · by_cases hr : r ∈ Ioc s T
        · rw [if_pos ⟨hr, hτr⟩, stopControl, if_pos hτr]
          simp only [b, hg, clippedTiltControl, if_pos hr, mul_one, spatialWeightIntegrand,
            indicator_of_mem hr]
        · rw [if_neg (fun h => hr h.1), stopControl, if_pos hτr]
          simp only [b, clippedTiltControl, if_neg hr, zero_mul]
      · rw [if_neg (fun h => hτr h.2), stopControl, if_neg hτr]
    rw [he]
    exact F.predictable_stopControl hτ (fun ω => hs.trans (hτs ω)) _ hbm
  have hkfit : ∀ᵐ ω ∂Q, ∀ᵐ p ∂intensity, k.val (ω, p) = c ω p.1 p.2 := by
    refine Filter.Eventually.filter_mono hQP.ae_le ?_
    have hmeas : MeasurableSet {z : Ω × SpaceTime | k.val z = c z.1 z.2.1 z.2.2} :=
      measurableSet_eq_fun (k.predictable.mono F.predictable_le le_rfl)
        (hcm.mono F.predictable_le le_rfl)
    apply (Measure.ae_ae_comm hmeas).mpr
    apply ae_of_all
    intro p
    by_cases hp : p.1 ∈ Ioc 0 T
    · filter_upwards [hk p.1 hp] with ω hω
      rw [hω p.2]
      by_cases h : p.1 ∈ Ioc s T ∧ p.1 ≤ τ ω
      · simp only [c, if_pos h, min_eq_left h.2]
      · simp only [c, if_neg h, mul_zero]
    · apply ae_of_all
      intro ω
      rw [hzero (ω, p) hp]
      have hp' : ¬(p.1 ∈ Ioc s T ∧ p.1 ≤ τ ω) := fun h => hp ⟨hs.trans_lt h.1.1, h.1.2⟩
      simp only [c, if_neg hp']
  let v : PredictableL2 (F.ofLikelihood hLm hLpos) :=
    { val := g.val
      predictable := g.predictable
      squareIntegrable := (g.squareIntegrable.smul_measure ENNReal.ofReal_ne_top).mono_measure
        (noiseProductMeasure_le_smul (likelihoodMeasure_le_smul hLb)) }
  refine ⟨hkfit, ⟨v, rfl, ?_⟩, ?_⟩
  · exact W.exists_shiftedRandomWeight_coordinate hLm hLpos (by norm_num : (0 : ℝ) ≤ 3 / 2)
      hLb k (Real.sqrt_nonneg _) hrow W' hW hs hsT w hunit g v hg rfl Y hYc hYm hYe τ hτ hτs hk
  · intro t ht x
    obtain ⟨v', hv', hEq⟩ := W.regularized_mild_under_likelihood hLm hLpos
      (by norm_num : (0 : ℝ) ≤ 3 / 2) hLb k (Real.sqrt_nonneg _) hrow W' hW η u d hmild t ht x
    refine ⟨v', hv', ?_⟩
    filter_upwards [hEq, hkfit] with ω hω hfit
    have hconv : driftConvolution (regularizedDriftSource η (fun ω r y => k.val (ω, r, y)) u) ω t x =
        driftConvolution (regularizedDriftSource η c u) ω t x := by
      apply integral_congr_ae
      exact hfit.mono fun p hp => by simp only [regularizedDriftSource, hp]
    simpa only [hconv] using hω

end SBM
