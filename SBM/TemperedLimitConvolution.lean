import SBM.TemperedLimitIntegrand
import SBM.PredictableVersion
import SBM.ContinuousTestedFieldMean
import SBM.HeatFlowMass
import SBM.AbsorptionClosedHeatRegularity

open MeasureTheory Set Filter Topology
open scoped NNReal InnerProductSpace

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

noncomputable def clampTime (T t : ℝ) : ℝ := min (max t 0) T

theorem clampTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampTime T t ∈ Icc 0 T :=
  ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩

theorem clampTime_eq_self {T t : ℝ} (ht : t ∈ Icc 0 T) : clampTime T t = t := by
  rw [clampTime, max_eq_left ht.1, min_eq_left ht.2]

theorem continuous_clampTime (T : ℝ) : Continuous (clampTime T) :=
  (continuous_id.max continuous_const).min continuous_const

/-- A cutoff convolution has a predictable representative. Its event
means are continuous and its second moments are bounded on the slab. -/
theorem WhiteNoise.exists_walshConvolution_eventMeans {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (H : ℝ≥0) (c : Ω × SpaceTime → ℝ)
    (hc : Measurable[F.predictable] c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ q, Integrable (fun ω => c (ω, q) ^ 2) P)
    (hb : ∀ q, (∫ ω, c (ω, q) ^ 2 ∂P) ≤ M) :
    let g (p : ℝ≥0 × ℝ) := PredictableL2.ofHeatWeight p.1.coe_nonneg p.2 c hc hi hb
    ∃ S : Field Ω, Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → S ω t x = 0) ∧
      (∀ (p : ℝ≥0 × ℝ), (fun ω => S ω p.1 p.2) =ᵐ[P] (W.walshIntegral.integral (g p) : Ω → ℝ)) ∧
      (∀ t ∈ Icc 0 (H : ℝ), ∀ x, Integrable (fun ω => S ω t x ^ 2) P ∧
        (∫ ω, S ω t x ^ 2 ∂P) ≤ M * (Real.sqrt H / Real.sqrt Real.pi)) ∧
      ∀ A : Set Ω, MeasurableSet A →
        Continuous (fun p : SpaceTime => ∫ ω in A, S ω (clampTime H p.1) p.2 ∂P) := by
  intro g
  have hcM := hc.mono F.predictable_le le_rfl
  obtain ⟨S, hS, hS₀, hVersion⟩ := W.exists_predictable_walshConvolution c hcM hM hi hb g (fun _ _ => rfl)
  refine ⟨S, hS.mono F.predictable_le le_rfl, hS₀, hVersion, ?_, ?_⟩
  · intro t ht x
    have he : (fun ω => S ω t x) =ᵐ[P] (W.walshIntegral.integral (g (t.toNNReal, x)) : Ω → ℝ) := by
      simpa only [Real.coe_toNNReal t ht.1] using hVersion (t.toNNReal, x)
    have he₂ : (fun ω => S ω t x ^ 2) =ᵐ[P]
        fun ω => W.walshIntegral.integral (g (t.toNNReal, x)) ω ^ 2 :=
      he.mono (fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
    have hE := (integral_convolutionEnergy_le ht.1 x (fun z => c z ^ 2) (hcM.pow_const 2)
      (fun _ => sq_nonneg _) hi hb).2
    refine ⟨(Lp.memLp (W.walshIntegral.integral _)).integrable_sq.congr he₂.symm, ?_⟩
    rw [integral_congr_ae he₂, W.integral_sq_walshIntegral]
    have hh : (fun z => (g (t.toNNReal, x)).val z ^ 2) =
        fun z => convolutionKernel t x z.2 ^ 2 * c z ^ 2 := by
      funext z
      change (convolutionKernel t.toNNReal x z.2 * c z) ^ 2 = _
      rw [Real.coe_toNNReal t ht.1, mul_pow]
    rw [hh]
    exact hE.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (Real.sqrt_nonneg _)) hM)
  · intro A hA
    let L := innerSL ℝ (indicatorConstLp 2 hA (measure_ne_top P A) (1 : ℝ))
    have hLap : Continuous (fun p : ℝ≥0 × ℝ => W.walshIntegral.integral (g p)) :=
      W.continuous_walshConvolution c hcM hM hi hb g (fun _ _ => rfl)
    let j (p : SpaceTime) : ℝ≥0 × ℝ := ((clampTime H p.1).toNNReal, p.2)
    have hj : Continuous j :=
      (continuous_real_toNNReal.comp ((continuous_clampTime H).comp continuous_fst)).prodMk continuous_snd
    refine (L.continuous.comp (hLap.comp hj)).congr ?_
    intro p
    change inner ℝ (indicatorConstLp 2 hA (measure_ne_top P A) (1 : ℝ))
      (W.walshIntegral.integral (g (j p))) = _
    rw [L2.inner_indicatorConstLp_one]
    apply integral_congr_ae
    have h := (hVersion (j p)).symm.filter_mono (ae_mono (Measure.restrict_le_self (s := A)))
    filter_upwards [h] with ω hω
    simpa only [j, Real.coe_toNNReal _ (clampTime_mem_Icc H.coe_nonneg p.1).1] using hω

end SBM
