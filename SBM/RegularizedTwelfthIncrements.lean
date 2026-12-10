import SBM.RegularizedTwelfthHeatEnergy
import SBM.ConvolutionSpatialBound
import SBM.WalshConvolutionContinuity
import SBM.WalshTwelfthPartitionEnergy

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The same-noise difference of two regularized Walsh convolutions
is controlled by the squared deterministic kernel difference and the
pointwise L⁶ field bound. -/
theorem WalshIntegral.eLpNorm_twelve_sq_sub_regularizedWeight (I : WalshIntegral W)
    (hWalsh : ∀ g : PredictableL2 F, walshMixedEnergy12 P g.val ≠ ∞ →
      eLpNorm (I.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val)
    {η : ℝ} (hη : 0 ≤ η) (u : Field Ω) (a b : SpaceTime → ℝ)
    (hab : Measurable (a - b)) (hEnergy : Integrable (fun z => (a z - b z) ^ 2) intensity)
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hMom : ∀ z, a z - b z ≠ 0 → eLpNorm (fun ω => u ω z.1 z.2) 6 P ≤ M)
    (g h : PredictableL2 F)
    (hg : g.val = fun z => a z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2))
    (hh : h.val = fun z => b z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)) :
    eLpNorm (fun ω => I.integral g ω - I.integral h ω) 12 P ^ 2 ≤
      11 * ENNReal.ofReal (∫ z, (a z - b z) ^ 2 ∂intensity) * M := by
  let k : PredictableL2 F :=
    { val := g.val - h.val
      predictable := g.predictable.sub h.predictable
      squareIntegrable := g.squareIntegrable.sub h.squareIntegrable }
  have hk : k.val = fun z => (a z.2 - b z.2) * regularizedCoeff η (u z.1 z.2.1 z.2.2) := by
    funext z
    simp only [k, hg, hh, Pi.sub_apply, sub_mul]
  have hE : walshMixedEnergy12 P k.val ≤ ENNReal.ofReal (∫ z, (a z - b z) ^ 2 ∂intensity) * M := by
    have he := walshMixedEnergy12_regularizedCoeff_mul_le hη (a - b) hab u hMom
    rw [hk]
    refine he.trans_eq ?_
    congr 1
    simp_rw [Pi.sub_apply, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    exact (ofReal_integral_eq_lintegral_ofReal hEnergy (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hfin := (hE.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM.lt_top)).ne
  have hI : I.integral k = I.integral g - I.integral h := by
    simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using I.linear 1 (-1) g h k
      (ae_of_all _ fun z => by simp [k, sub_eq_add_neg])
  have he : (I.integral k : Ω → ℝ) =ᵐ[P] fun ω => I.integral g ω - I.integral h ω := by
    rw [hI]
    exact Lp.coeFn_sub _ _
  rw [← eLpNorm_congr_ae he, mul_assoc]
  exact (hWalsh k hfin).trans (mul_le_mul_left' hE 11)

/-- On a bounded time interval the squared L¹² norm of a same-noise
heat-convolution increment scales as the square root of time distance
plus the spatial distance. -/
theorem WalshIntegral.eLpNorm_twelve_sq_sub_regularizedConvolution (I : WalshIntegral W)
    (hWalsh : ∀ g : PredictableL2 F, walshMixedEnergy12 P g.val ≠ ∞ →
      eLpNorm (I.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val)
    {η s t T : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsT : s ≤ T) (htT : t ≤ T)
    (u : Field Ω) (x y : ℝ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hMom : ∀ z : SpaceTime, z.1 ∈ Ioo 0 T → eLpNorm (fun ω => u ω z.1 z.2) 6 P ≤ M)
    (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (hh : h.val = regularizedConvolutionIntegrand η u s y) :
    eLpNorm (fun ω => I.integral g ω - I.integral h ω) 12 P ^ 2 ≤
      11 * ENNReal.ofReal (4 * (Real.sqrt (|t - s| / 2) + |x - y|) / Real.sqrt Real.pi) * M := by
  have hb (z : SpaceTime) (hz : convolutionKernel t x z - convolutionKernel s y z ≠ 0) :
      eLpNorm (fun ω => u ω z.1 z.2) 6 P ≤ M := by
    apply hMom z
    by_contra hn
    have ht' : ¬(0 < z.1 ∧ z.1 < t) := fun h => hn ⟨h.1, h.2.trans_le htT⟩
    have hs' : ¬(0 < z.1 ∧ z.1 < s) := fun h => hn ⟨h.1, h.2.trans_le hsT⟩
    exact hz (by simp [convolutionKernel, ht', hs'])
  refine (I.eLpNorm_twelve_sq_sub_regularizedWeight hWalsh hη u (convolutionKernel t x) (convolutionKernel s y)
    ((measurable_convolutionKernel t x).sub (measurable_convolutionKernel s y))
    (integrable_sq_sub_convolutionKernel hs ht x y) hM hb g h hg hh).trans ?_
  apply mul_le_mul_right' _ M
  apply mul_le_mul_left' _ 11
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * (2 * Real.sqrt (|t - s| / 2) / Real.sqrt Real.pi + 2 * |x - y| / Real.sqrt Real.pi) :=
      (integral_sq_sub_convolutionKernel_le hs ht x y).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (integral_sq_sub_convolutionKernel_space_le hs x y) _)
          (by norm_num))
    _ = _ := by ring

/-- A squared L¹² norm bound gives the corresponding twelfth moment
bound, including integrability of the twelfth power. -/
theorem integral_twelfth_le_of_eLpNorm_twelve_sq_le {X : Ω → ℝ} (hX : AEStronglyMeasurable X P)
    {C : ℝ} (hC : 0 ≤ C) (h : eLpNorm X 12 P ^ 2 ≤ ENNReal.ofReal C) :
    MemLp X 12 P ∧ (∫ ω, X ω ^ 12 ∂P) ≤ C ^ 6 := by
  have hXp : MemLp X 12 P :=
    ⟨hX, lt_top_iff_ne_top.mpr fun ht => by simp [ht] at h⟩
  have hI : 0 ≤ ∫ ω, X ω ^ 12 ∂P := integral_nonneg fun _ => by positivity
  rw [eLpNorm_twelve_sq_eq_ofReal_sixthRoot hXp, ENNReal.ofReal_le_ofReal_iff hC] at h
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hI _) h (by norm_num : (0 : ℝ) ≤ 6)
  rw [← Real.rpow_mul hI, show (1 / 6 : ℝ) * 6 = 1 by norm_num, Real.rpow_one, Real.rpow_ofNat] at he
  exact ⟨hXp, he⟩

/-- The twelfth moment of a heat-convolution increment satisfies the
moment estimate used on a unit time-space rectangle. -/
theorem WalshIntegral.integral_twelfth_sub_regularizedConvolution_le (I : WalshIntegral W)
    (hWalsh : ∀ g : PredictableL2 F, walshMixedEnergy12 P g.val ≠ ∞ →
      eLpNorm (I.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val)
    {η s t T : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsT : s ≤ T) (htT : t ≤ T)
    (u : Field Ω) (x y : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hMom : ∀ z : SpaceTime, z.1 ∈ Ioo 0 T → eLpNorm (fun ω => u ω z.1 z.2) 6 P ≤ ENNReal.ofReal M)
    (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (hh : h.val = regularizedConvolutionIntegrand η u s y)
    {δ : ℝ} (hδ : δ ≤ 1) (hTime : |t - s| ≤ δ) (hSpace : |x - y| ≤ δ) :
    MemLp (fun ω => I.integral g ω - I.integral h ω) 12 P ∧
      (∫ ω, (I.integral g ω - I.integral h ω) ^ 12 ∂P) ≤
        (88 * M / Real.sqrt Real.pi) ^ 6 * δ ^ 3 := by
  let E := 4 * (Real.sqrt (|t - s| / 2) + |x - y|) / Real.sqrt Real.pi
  have hE : 0 ≤ E := by unfold E; positivity
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans hTime
  have hK : 0 ≤ 88 * M / Real.sqrt Real.pi := by positivity
  have hNorm := I.eLpNorm_twelve_sq_sub_regularizedConvolution hWalsh hη hs ht hsT htT u x y
    ENNReal.ofReal_ne_top hMom g h hg hh
  have hNorm' : eLpNorm (fun ω => I.integral g ω - I.integral h ω) 12 P ^ 2 ≤ ENNReal.ofReal (11 * E * M) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 11 * E), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 11)]
    simpa only [ENNReal.ofReal_ofNat] using hNorm
  have hSize : 11 * E * M ≤ (88 * M / Real.sqrt Real.pi) * Real.sqrt δ := by
    have hts := Real.sqrt_le_sqrt (show |t - s| / 2 ≤ δ by linarith [abs_nonneg (t - s)])
    have hroot : Real.sqrt δ ≤ 1 := by simpa using Real.sqrt_le_sqrt hδ
    have hδroot : δ ≤ Real.sqrt δ := by
      nlinarith [Real.sq_sqrt hδ₀, mul_nonneg (Real.sqrt_nonneg δ) (sub_nonneg.mpr hroot)]
    have hxy := hSpace.trans hδroot
    have haux : Real.sqrt (|t - s| / 2) + |x - y| ≤ 2 * Real.sqrt δ := by linarith
    unfold E
    have hmul := mul_le_mul_of_nonneg_left haux (show 0 ≤ 44 * M / Real.sqrt Real.pi by positivity)
    convert hmul using 1 <;> ring
  have hI := integral_twelfth_le_of_eLpNorm_twelve_sq_le
    ((Lp.aestronglyMeasurable (I.integral g)).sub (Lp.aestronglyMeasurable (I.integral h)))
    (mul_nonneg hK (Real.sqrt_nonneg δ)) (hNorm'.trans (ENNReal.ofReal_le_ofReal hSize))
  refine ⟨hI.1, hI.2.trans_eq ?_⟩
  rw [mul_pow, show (Real.sqrt δ) ^ 6 = ((Real.sqrt δ) ^ 2) ^ 3 by ring, Real.sq_sqrt hδ₀]

end SBM
