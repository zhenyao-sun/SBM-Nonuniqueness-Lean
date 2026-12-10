import SBM.TiltedGaussianProcess
import SBM.TiltedWalshDrift
import SBM.WalshSpatialEnvelope
import SBM.WhiteNoiseWeightLimit
import SBM.WhiteNoiseWeightedProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A bounded affine Walsh likelihood changes each deterministic
spatial coordinate by its reciprocal-density drift. The corrected
coordinate has exact Gaussian increments independent of the past. -/
theorem WhiteNoise.exists_affineLikelihood_correctedSpatial_law_indep
    (W : WhiteNoise F) (k : PredictableL2 F) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {L : Ω → ℝ} (hL : Measurable L) (hLi : Integrable L P)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hmean : (∫ ω, L ω ∂P) = 1)
    {M : ℝ} (hM : 0 < M) (hLb : ∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ M)
    (hD : ∀ t ∈ Icc (0 : ℝ) T,
      (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] P[L | F.filtration t])
    {b : ℝ → ℝ} (hb : MemLp b 2 volume)
    (hbound : ∀ ω, ∀ r ∈ Ioc (0 : ℝ) T, ∀ y, |k.val (ω, r, y)| ≤ |b y|) :
    ∃ Z : ℝ → Ω → ℝ, ∃ k' : PredictableL2 F,
      (∀ t, Z t =ᵐ[P] W.walshProcess k t) ∧
      k'.val = (fun z => if z.2.1 ∈ Ioc 0 T then
        (a / max (1 / 2) (1 + a * Z z.2.1 z.1)) * k.val z else 0) ∧
      ∀ {w : ℝ → ℝ} (hw : Measurable w) (hW : MemLp w 2 volume),
      let g := (PredictableL2.ofSpatialWeight le_rfl hT hw hW : PredictableL2 F)
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
        let Y := (W.walshProcess g t - k'.crossEnergy g t) -
          (W.walshProcess g s - k'.crossEnergy g s)
        HasLaw Y (gaussianReal 0 (((∫ y, w y ^ 2) * (t - s)).toNNReal))
          (likelihoodMeasure P L) ∧
        Indep ((borel ℝ).comap Y) (F.filtration s) (likelihoodMeasure P L) := by
  obtain ⟨Z, k', hZe, hk', hMart⟩ :=
    W.exists_affineLikelihood_walshDrift_all k a T hL hLi hL₀ hmean hM hLb hD
  refine ⟨Z, k', hZe, hk', ?_⟩
  intro w hw hW g
  let c := ∫ y, b y ^ 2
  have hc : 0 ≤ c := integral_nonneg fun _ => sq_nonneg _
  let B (y : ℝ) := 2 * |a| * (|b y| * |w y|)
  have hBi : Integrable B volume := by
    simpa only [B, Real.norm_eq_abs] using (hb.norm.integrable_mul hW.norm).const_mul (2 * |a|)
  have hB₀ : 0 ≤ ∫ y, B y := integral_nonneg fun _ => by unfold B; positivity
  have hcross (ω : Ω) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) T) (y : ℝ) :
      |k'.val (ω, r, y) * g.val (ω, r, y)| ≤ B y := by
    rw [hk']
    change |(if r ∈ Ioc 0 T then
      (a / max (1 / 2) (1 + a * Z r ω)) * k.val (ω, r, y) else 0) *
        spatialWeightIntegrand w 0 T (r, y)| ≤ _
    rw [if_pos hr]
    simp only [spatialWeightIntegrand, indicator_of_mem hr, abs_mul, abs_div]
    let D := max (1 / 2) (1 + a * Z r ω)
    have hDlo : 1 / 2 ≤ D := le_max_left _ _
    have hDpos : 0 < D := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hDlo
    have hdiv : |a| / |D| ≤ 2 * |a| := by
      rw [abs_of_pos hDpos, div_le_iff₀ hDpos]
      nlinarith [mul_le_mul_of_nonneg_left hDlo (abs_nonneg a)]
    unfold B
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hdiv (hbound ω r hr y) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  intro s₀ hs₀ t₀ ht₀ hst₀
  refine gaussian_law_indep_under_likelihood F hL hLi hL₀ hmean hM.le (hLb.mono fun _ h => h.2)
    (W.walshProcess g) (k'.crossEnergy g) (fun t _ => ((W.walshProcess_martingale g).1 t).measurable)
    (fun t _ => k'.measurable_crossEnergy g t) (hMart g) (σ := ∫ y, w y ^ 2) (integral_nonneg fun _ => sq_nonneg _)
    (K := |a| * Real.sqrt c) (by positivity) hB₀ ?_ ?_ ?_ hs₀ ht₀ hst₀
  · intro s hs t ht hst
    have he := W.walshProcess_spatialWeight_increment le_rfl hs.1 hst ht.2 hw hW
    have hG := W.spatialWeight_law_indep hs.1 hst hw hW
    exact ⟨by simpa only [mul_comm] using hG.1.congr he, indep_comap_of_ae_eq hG.2 he⟩
  · intro s hs t ht hst
    have hΔ : (fun ω => (P[L | F.filtration t] ω - P[L | F.filtration s] ω) ^ 2) =ᵐ[P]
        fun ω => a ^ 2 * (W.walshProcess k t ω - W.walshProcess k s ω) ^ 2 := by
      filter_upwards [hD s hs, hD t ht] with ω h₁ h₂
      rw [← h₁, ← h₂]
      ring
    rw [integral_congr_ae hΔ, integral_const_mul]
    have h := W.integral_sq_walsh_increment_le_spatialEnvelope k hs.1 hst hb
      (fun ω r hr y => hbound ω r ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩ y)
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans_eq ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt hc]
    unfold c
    ring
  · intro s hs t ht hst
    exact k'.abs_crossEnergy_sub_le_spatialEnvelope g hs.1 hst hBi
      (fun ω r hr y => hcross ω r ⟨hs.1.trans_lt hr.1, hr.2.trans ht.2⟩ y)

end SBM
