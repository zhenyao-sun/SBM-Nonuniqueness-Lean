import SBM.RandomSourceBrownian
import SBM.WalshPullback

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Almost-sure agreement of proposal centers gives the same Walsh
coordinate on the whole corresponding deterministic slot. -/
theorem WhiteNoise.walshProcess_startMeasurableBump_congr (W : WhiteNoise F)
    {s T m : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hm : 0 < m)
    {X X' : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hX' : Measurable[F.filtration s] X')
    (he : X =ᵐ[P] X') {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) (t : ℝ) :
    W.walshProcess (PredictableL2.ofStartMeasurableBump hs hsT hm hX hw hunit) t =ᵐ[P]
      W.walshProcess (PredictableL2.ofStartMeasurableBump hs hsT hm hX' hw hunit) t := by
  let g := PredictableL2.ofStartMeasurableBump (F := F) hs hsT hm hX hw hunit
  let g' := PredictableL2.ofStartMeasurableBump (F := F) hs hsT hm hX' hw hunit
  let k := g.restrictTime t
  let k' := g'.restrictTime t
  have hval : k.val =ᵐ[noiseProductMeasure P] k'.val := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (k.predictable.mono F.predictable_le le_rfl) (k'.predictable.mono F.predictable_le le_rfl))).mpr
    filter_upwards [he] with ω hω
    refine ae_of_all _ fun p => ?_
    change (timeCut Ω t).indicator
      (fun z => spatialWeightIntegrand (SelectionSourceBudget.sourceBump m (X z.1) w) s T z.2) (ω, p) =
      (timeCut Ω t).indicator
      (fun z => spatialWeightIntegrand (SelectionSourceBudget.sourceBump m (X' z.1) w) s T z.2) (ω, p)
    by_cases hp : (ω, p) ∈ timeCut Ω t
    · rw [indicator_of_mem hp, indicator_of_mem hp, hω]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  have hI : W.walshIntegral.integral k = W.walshIntegral.integral k' := by
    simpa only [one_smul, zero_smul, add_zero] using W.walshIntegral.linear 1 0 k' k' k
      (hval.mono fun _ h => by simpa only [one_mul, zero_mul, add_zero] using h)
  have h := W.walshProcess_ae_eq g t
  rw [show g.restrictTime t = k from rfl, hI] at h
  exact h.trans (W.walshProcess_ae_eq g' t).symm

/-- The random-center Walsh coordinate is compatible with a filtered
realization of the same noise and proposal data. -/
theorem WhiteNoise.walshProcess_startMeasurableBump_pullback
    {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {F' : StochasticBasis Ξ Q} (W : WhiteNoise F) (W' : WhiteNoise F')
    {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hW : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ)
    {s T m : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hm : 0 < m)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X)
    {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) (t : ℝ) :
    W'.walshProcess
        (PredictableL2.ofStartMeasurableBump hs hsT hm (hX.comp (hF s hs)) hw hunit) t =ᵐ[Q]
      W.walshProcess (PredictableL2.ofStartMeasurableBump hs hsT hm hX hw hunit) t ∘ ψ := by
  exact W.walshProcess_pullback_ae_eq W' hψ hF hW
    (PredictableL2.ofStartMeasurableBump hs hsT hm hX hw hunit) t

end SBM
