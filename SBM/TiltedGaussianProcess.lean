import SBM.GaussianConditionalLaw
import SBM.TiltedConditionalVariance
import SBM.TiltedGaussianDriftMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 800000 in
/-- A drift-corrected martingale preserves the Gaussian increment
law under bounded change of density when the density has a Brownian
L² increment bound and the drift has bounded speed. -/
theorem gaussian_law_indep_under_likelihood
    (F : StochasticBasis Ω P) {T : ℝ} {L : Ω → ℝ}
    (hLm : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1) {M : ℝ} (hM : 0 ≤ M)
    (hLb : ∀ᵐ ω ∂P, L ω ≤ M)
    (X V : ℝ → Ω → ℝ) (hX : ∀ r ∈ Icc (0 : ℝ) T, Measurable[F.filtration r] (X r))
    (hV : ∀ r ∈ Icc (0 : ℝ) T, Measurable[F.filtration r] (V r))
    (hMart : Martingale (fun r : Icc (0 : ℝ) T => X r - V r) (F.intervalFiltration T)
      (likelihoodMeasure P L))
    {σ : ℝ} (hσ : 0 ≤ σ) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hGaussian : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, a ≤ b →
      HasLaw (X b - X a) (gaussianReal 0 (σ * (b - a)).toNNReal) P ∧
      Indep ((borel ℝ).comap (X b - X a)) (F.filtration a) P)
    (hDensity : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, a ≤ b →
      (∫ ω, (P[L | F.filtration b] ω - P[L | F.filtration a] ω) ^ 2 ∂P) ≤ K ^ 2 * (b - a))
    (hDrift : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, a ≤ b →
      ∀ᵐ ω ∂P, |V b ω - V a ω| ≤ B * (b - a))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    let Z := (X t - V t) - (X s - V s)
    HasLaw Z (gaussianReal 0 (σ * (t - s)).toNNReal) (likelihoodMeasure P L) ∧
      Indep ((borel ℝ).comap Z) (F.filtration s) (likelihoodMeasure P L) := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  let Y (r : ℝ) := X r - V r
  have hsub : Icc s t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs.1 ht.2
  have hYm (r : ℝ) (hr : r ∈ Icc s t) : Measurable[F.filtration r] (Y r) := by
    letI : MeasurableSpace Ω := F.filtration r
    exact (hX r (hsub hr)).sub (hV r (hsub hr))
  have hiY {a b : ℝ} :
      (Y b - Y a) = (X b - X a) - (V b - V a) := by
    ext ω
    simp only [Y, Pi.sub_apply]
    ring
  let A := max T 1
  have hA : 1 ≤ A := le_max_right _ _
  have h2A : 0 ≤ A := zero_le_one.trans hA
  have hm δ (h₀ : 0 ≤ δ) (hd : δ ≤ A) :
      δ ^ 2 ≤ A * (δ * Real.sqrt δ) ∧ δ ^ 3 ≤ A ^ 2 * (δ * Real.sqrt δ) := by
    have hsqrt : Real.sqrt δ ≤ A := by
      refine (Real.sqrt_le_sqrt hd).trans ?_
      calc
        Real.sqrt A ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h2A (sub_nonneg.mpr hA)])
        _ = A := Real.sqrt_sq h2A
    have hsq := Real.sq_sqrt h₀
    have h₁ := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg h₀ (Real.sqrt_nonneg δ))
    have h₂ := mul_le_mul h₁ hd h₀ (by positivity)
    constructor <;> nlinarith only [h₁, h₂, congrArg (δ * ·) hsq, congrArg (δ ^ 2 * ·) hsq]
  have hMom (a : ℝ) (ha : a ∈ Icc s t) (b : ℝ) (hb : b ∈ Icc s t) (hab : a ≤ b) :
      Integrable (Y b - Y a) Q ∧ Integrable (fun ω => (Y b ω - Y a ω) ^ 2) Q ∧
      Integrable (fun ω => |Y b ω - Y a ω| ^ 3) Q ∧
      (∫ ω, |(Y b ω - Y a ω) ^ 2 - (X b ω - X a ω) ^ 2| ∂Q) ≤
        (2 * B * M * Real.sqrt σ + B ^ 2 * A) * ((b - a) * Real.sqrt (b - a)) ∧
      (∫ ω, |Y b ω - Y a ω| ^ 3 ∂Q) ≤
        (4 * (M * Real.sqrt 3 * σ * Real.sqrt σ + B ^ 3 * A ^ 2)) *
          ((b - a) * Real.sqrt (b - a)) := by
    let d := b - a
    have hd : 0 ≤ d := sub_nonneg.mpr hab
    have hdA : d ≤ A := (sub_le_self _ (hsub ha).1).trans ((hsub hb).2.trans (le_max_left _ _))
    have hd' := hm d hd hdA
    have hcoe : ((σ * (b - a)).toNNReal : ℝ) = σ * (b - a) :=
      Real.coe_toNNReal _ (mul_nonneg hσ hd)
    have hVdiff : Measurable (V b - V a) := ((hV b (hsub hb)).mono (F.filtration.le b) le_rfl).sub
      ((hV a (hsub ha)).mono (F.filtration.le a) le_rfl)
    have hm' := likelihood_gaussian_drift_moments hLm hL₀ hLi hmean hM hLb
      (hGaussian a (hsub ha) b (hsub hb) hab).1 hVdiff (mul_nonneg hB hd)
      (hDrift a (hsub ha) b (hsub hb) hab)
    have heq (ω : Ω) : Y b ω - Y a ω = (X b ω - X a ω) - (V b ω - V a ω) :=
      congrFun (hiY (a := a) (b := b)) ω
    obtain ⟨hI, hI₂, hI₃, hsq, hc⟩ := hm'
    refine ⟨(hiY (a := a) (b := b)).symm ▸ hI, ?_, ?_, ?_, ?_⟩
    · simpa only [Pi.sub_apply, ← heq] using hI₂
    · simpa only [Pi.sub_apply, ← heq] using hI₃
    · simp only [Pi.sub_apply, ← heq] at hsq
      rw [hcoe, Real.sqrt_mul hσ] at hsq
      refine hsq.trans ?_
      have hh := mul_le_mul_of_nonneg_left hd'.1 (sq_nonneg B)
      dsimp only [d] at hh
      nlinarith only [hh]
    · simp only [Pi.sub_apply, ← heq] at hc
      rw [hcoe, Real.sqrt_mul hσ] at hc
      refine hc.trans ?_
      have hh := mul_le_mul_of_nonneg_left hd'.2 (pow_nonneg hB 3)
      dsimp only [d] at hh
      nlinarith only [hh]
  have hStep₂ (a : ℝ) (ha : a ∈ Icc s t) (b : ℝ) (hb : b ∈ Icc s t) (hab : a ≤ b)
      (H : Ω → ℂ) (hH : Measurable[F.filtration a] H) (hHb : ∀ ω, ‖H ω‖ ≤ 1) :
      ‖∫ ω, H ω * (((Y b ω - Y a ω) ^ 2 - σ * (b - a) : ℝ) : ℂ) ∂Q‖ ≤
        (K * Real.sqrt 2 * σ + 2 * B * M * Real.sqrt σ + B ^ 2 * A) *
          ((b - a) * Real.sqrt (b - a)) := by
    have hd : 0 ≤ b - a := sub_nonneg.mpr hab
    have hXdiff : Measurable[F.filtration b] (X b - X a) := by
      have ha' := (hX a (hsub ha)).mono (F.filtration.mono hab) le_rfl
      letI : MeasurableSpace Ω := F.filtration b
      exact (hX b (hsub hb)).sub ha'
    have hG := hGaussian a (hsub ha) b (hsub hb) hab
    have hBase := norm_test_centeredSquare_likelihood_le (F.filtration.mono hab) (F.filtration.le b)
      hLm hL₀ hLb hXdiff hG.1 hG.2 hH hHb
    have hDensity' := Real.sqrt_le_sqrt (hDensity a (hsub ha) b (hsub hb) hab)
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hDensity'
    simp only [Pi.sub_apply, Real.coe_toNNReal _ (mul_nonneg hσ hd)] at hBase
    have hBase' := hBase.trans (mul_le_mul_of_nonneg_right hDensity'
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hσ hd)))
    have hMom' := hMom a ha b hb hab
    let J := fun ω => (X b ω - X a ω) ^ 2 - σ * (b - a)
    let G := fun ω => (Y b ω - Y a ω) ^ 2 - (X b ω - X a ω) ^ 2
    have hX₂ : Integrable (fun ω => (X b ω - X a ω) ^ 2) Q :=
      (integrable_likelihoodMeasure_of_bounded hLm hL₀ hLb
        ((memLp_sq_of_gaussian_increment hG.1).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))).1
    have hH' := hH.mono (F.filtration.le a) le_rfl
    have hi {U : Ω → ℝ} (hU : Integrable U Q) : Integrable (fun ω => H ω * (U ω : ℂ)) Q := by
      apply hU.norm.mono'
        (hH'.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hU.1))
      exact ae_of_all _ fun ω => by
        rw [Pi.mul_apply, norm_mul, Complex.norm_real]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hHb ω) (norm_nonneg (U ω))
    have hJi : Integrable (fun ω => H ω * (J ω : ℂ)) Q := hi (hX₂.sub (integrable_const (σ * (b - a))))
    have hGi : Integrable (fun ω => H ω * (G ω : ℂ)) Q := hi (hMom'.2.1.sub hX₂)
    have heq : (fun ω => H ω * (((Y b ω - Y a ω) ^ 2 - σ * (b - a) : ℝ) : ℂ)) =
        (fun ω => H ω * (J ω : ℂ)) + (fun ω => H ω * (G ω : ℂ)) := by
      ext ω
      simp only [Pi.add_apply, J, G, Complex.ofReal_sub]
      ring
    rw [heq, integral_add' hJi hGi]
    have hNorm : ‖∫ ω, H ω * (G ω : ℂ) ∂Q‖ ≤ ∫ ω, |G ω| ∂Q :=
      norm_integral_le_of_norm_le (hMom'.2.1.sub hX₂).abs
      (ae_of_all Q fun ω => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hHb ω) (abs_nonneg (G ω)))
    refine (norm_add_le _ _).trans ((add_le_add hBase' (hNorm.trans hMom'.2.2.2.1)).trans_eq ?_)
    ring
  refine gaussian_law_indep_of_setIntegral_phase (F.filtration.le s)
    ((hYm t ⟨hst, le_rfl⟩).mono (F.filtration.le t) le_rfl |>.sub
      ((hYm s ⟨le_rfl, hst⟩).mono (F.filtration.le s) le_rfl))
    (mul_nonneg hσ (sub_nonneg.mpr hst)) ?_
  intro u S hS
  have hv := setIntegral_gaussianPhase_eq_of_local F.filtration hst Y hYm hσ
    (K * Real.sqrt 2 * σ + 2 * B * M * Real.sqrt σ + B ^ 2 * A)
    (4 * (M * Real.sqrt 3 * σ * Real.sqrt σ + B ^ 3 * A ^ 2))
    (fun a ha b hb hab => ⟨(hMom a ha b hb hab).1, (hMom a ha b hb hab).2.1, (hMom a ha b hb hab).2.2.1⟩)
    ?_ (fun a ha b hb hab H hH hHb => by simpa only [mul_assoc] using hStep₂ a ha b hb hab H hH hHb)
    (fun a ha b hb hab => by simpa only [mul_assoc] using (hMom a ha b hb hab).2.2.2.2) u hS
  · change (∫ ω in S, gaussianPhase u (Y t ω - Y s ω) ∂Q) = _
    rw [hv]
    congr 2
    push_cast
    ring
  · intro a ha b hb hab H hH hHb
    let p : Icc (0 : ℝ) T := ⟨a, hsub ha⟩
    let q : Icc (0 : ℝ) T := ⟨b, hsub hb⟩
    have hp : p ≤ q := hab
    have he₁ : Q[Y b | F.filtration a] =ᵐ[Q] Y a := hMart.condExp_ae_eq hp
    have he₂ : Q[Y a | F.filtration a] = Y a :=
      condExp_of_stronglyMeasurable (F.filtration.le a) (hYm a ha).stronglyMeasurable (hMart.integrable p)
    have he' : Q[Y b - Y a | F.filtration a] =ᵐ[Q] 0 := by
      refine (condExp_sub (hMart.integrable q) (hMart.integrable p) _).trans ?_
      filter_upwards [he₁] with ω hω
      rw [Pi.sub_apply, hω, he₂, sub_self, Pi.zero_apply]
    exact integral_test_mul_eq_zero_of_condExp (F.filtration.le a) (hMom a ha b hb hab).1 he' hH hHb

end SBM
