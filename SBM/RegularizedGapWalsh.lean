import SBM.RegularizedMassWalsh
import SBM.RegularizedGapLikelihood
import SBM.TiltedWalshCompensation

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F} {η : ℝ}

/-- A continuous version of the actual ordered gap is driven by the
difference of its two regularized Walsh coefficients. -/
theorem RegularizedReplayState.exists_continuous_gap_mass_walsh
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (V : RegularizedReplayState W η (BoundedPredictableField.freeHeat g hg hBg))
    (hU : U.control = fun _ _ _ => 0) (hV : V.control = fun _ _ _ => 0)
    (hfi : Integrable f) (hgi : Integrable g) (hη : 0 ≤ η)
    (hV₀ : ∀ ω t x, 0 ≤ V.field ω t x)
    (hOrder : ∀ ω t x, V.field ω t x ≤ U.field ω t x)
    {z : ℝ} (hz : 0 < z) (hzEq : z = (∫ x, f x) - ∫ x, g x) (T : ℝ) :
    ∃ K : PredictableL2 F,
      K.val = (timeCut Ω T).indicator (fun p =>
        regularizedCoeff η (U.field p.1 p.2.1 p.2.2) -
          regularizedCoeff η (V.field p.1 p.2.1 p.2.2)) ∧
      ∃ M : ℝ → Ω → ℝ,
        (∀ ω, Continuous fun t => M t ω) ∧ (∀ t ω, 0 ≤ M t ω) ∧
        (∀ t ≥ 0, Measurable[F.filtration t] (M t)) ∧
        (∀ t ∈ Icc 0 T, M t =ᵐ[P] fun ω => z + W.walshProcess K t ω) ∧
        (∀ t ∈ Ioc 0 T, M t =ᵐ[P] fun ω => ∫ x, U.field ω t x - V.field ω t x) ∧
        (∀ t ∈ Icc 0 T, (fun ω => M t ω / z) =ᵐ[P]
          regularizedGapLikelihood U.field V.field z t) ∧
        Martingale (fun t : Icc (0 : ℝ) T =>
          fun ω => (M t ω - z) ^ 2 - K.crossEnergy K t ω) (F.intervalFiltration T) P ∧
        (∀ᵐ ω ∂likelihoodMeasure P (regularizedGapLikelihood U.field V.field z T),
          ∀ t ∈ Icc 0 T, 0 < M t ω) := by
  have hU₀ (ω : Ω) (t x : ℝ) : 0 ≤ U.field ω t x := (hV₀ ω t x).trans (hOrder ω t x)
  obtain ⟨J, hJ, A, hAc, hAm, hAe, hAfield⟩ :=
    U.exists_continuous_unforced_mass hf hBf hU hfi hη hU₀ T
  obtain ⟨L, hL, B, hBc, hBm, hBe, hBfield⟩ :=
    V.exists_continuous_unforced_mass hg hBg hV hgi hη hV₀ T
  let K : PredictableL2 F := ⟨J.val - L.val,
    J.predictable.sub L.predictable, J.squareIntegrable.sub L.squareIntegrable⟩
  have hK : K.val = (timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (U.field p.1 p.2.1 p.2.2) -
        regularizedCoeff η (V.field p.1 p.2.1 p.2.2)) := by
    funext p
    change (J.val - L.val) p = _
    rw [Pi.sub_apply, hJ, hL]
    by_cases hp : p ∈ timeCut Ω T
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp, sub_self]
  have hI : W.walshIntegral.integral K = W.walshIntegral.integral J - W.walshIntegral.integral L := by
    simpa only [one_smul, neg_smul, sub_eq_add_neg] using
      W.walshIntegral.linear 1 (-1) J L K (ae_of_all _ fun _ => by
        simp [K, sub_eq_add_neg])
  have hProcess (t : ℝ) :
      W.walshProcess K t =ᵐ[P] W.walshProcess J t - W.walshProcess L t := by
    have hi (X : PredictableL2 F) : Integrable (W.walshIntegral.integral X : Ω → ℝ) P :=
      (Lp.memLp (W.walshIntegral.integral X)).integrable (by norm_num)
    unfold WhiteNoise.walshProcess
    rw [hI]
    exact (condExp_congr_ae (Lp.coeFn_sub _ _)).trans (condExp_sub (hi J) (hi L) _)
  let M (t : ℝ) (ω : Ω) := max 0 (A t ω - B t ω)
  have hM (t : ℝ) (ht : 0 ≤ t) : Measurable[F.filtration t] (M t) :=
    measurable_const.max ((hAm t ht).sub (hBm t ht))
  have hField (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (fun ω => A t ω - B t ω) =ᵐ[P] fun ω => ∫ x, U.field ω t x - V.field ω t x := by
    filter_upwards [hAfield t ht, hBfield t ht,
      (U.integrable_unforced_spatial_field hf hBf hU hfi ht.1 (fun ω x => hU₀ ω t x)).prod_right_ae,
      (V.integrable_unforced_spatial_field hg hBg hV hgi ht.1 (fun ω x => hV₀ ω t x)).prod_right_ae]
      with ω hA hB hUi hVi
    rw [hA, hB, integral_sub hUi hVi]
  have hAtZero (t : ℝ) (ht : t = 0) : (fun ω => A t ω - B t ω) =ᵐ[P] fun _ => z := by
    subst t
    filter_upwards [hAe 0, hBe 0,
      W.condExp_walshIntegral_nonpos J (s := 0) le_rfl,
      W.condExp_walshIntegral_nonpos L (s := 0) le_rfl] with ω ha hb hj hl
    change W.walshProcess J 0 ω = 0 at hj
    change W.walshProcess L 0 ω = 0 at hl
    simpa only [ha, hb, hj, hl, add_zero] using hzEq.symm
  have hMraw (t : ℝ) (ht : t ∈ Icc 0 T) : M t =ᵐ[P] fun ω => A t ω - B t ω := by
    rcases ht.1.eq_or_lt with he | hlt
    · exact (hAtZero t he.symm).mono fun ω hω => by
        change max 0 (A t ω - B t ω) = A t ω - B t ω
        change A t ω - B t ω = z at hω
        rw [hω, max_eq_right hz.le]
    · exact (hField t ⟨hlt, ht.2⟩).mono fun ω hω => by
        change max 0 (A t ω - B t ω) = A t ω - B t ω
        change A t ω - B t ω = (∫ x, U.field ω t x - V.field ω t x) at hω
        rw [hω, max_eq_right]
        exact integral_nonneg fun x => sub_nonneg.mpr (hOrder ω t x)
  have hMW (t : ℝ) (ht : t ∈ Icc 0 T) :
      M t =ᵐ[P] fun ω => z + W.walshProcess K t ω := by
    filter_upwards [hMraw t ht, hAe t, hBe t, hProcess t] with ω hMω hAω hBω hKω
    rw [hMω, hAω, hBω]
    simp only [Pi.sub_apply] at hKω
    rw [hKω, hzEq]
    ring
  obtain ⟨hD, hD₀, hDmean, hDgap⟩ := U.gap_likelihood_martingale hf hg hBf hBg V hU hV hfi hgi hη
    hV₀ hOrder hz hzEq
  have hMassDensity (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun ω => M t ω / z) =ᵐ[P] regularizedGapLikelihood U.field V.field z t := by
    rcases ht.1.eq_or_lt with he | hlt
    · filter_upwards [hMraw t ht, hAtZero t he.symm] with ω hm hz'
      rw [hm, hz', div_self hz.ne', regularizedGapLikelihood, if_neg (not_lt.mpr he.symm.le)]
    · filter_upwards [hMraw t ht, hField t ⟨hlt, ht.2⟩, hDgap t hlt] with ω hm hF hDω
      rw [hm, hF, hDω]
  have hMC (ω : Ω) : Continuous fun t => M t ω :=
    continuous_const.max ((hAc ω).sub (hBc ω))
  refine ⟨K, hK, M, hMC, fun t ω => le_max_left _ _, hM, hMW, ?_, hMassDensity, ?_, ?_⟩
  · intro t ht
    exact (hMraw t ⟨ht.1.le, ht.2⟩).trans (hField t ht)
  · let R (t : Icc (0 : ℝ) T) := W.crossCompensated K K t
    let lift (t : Icc (0 : ℝ) T) : ℝ≥0 := ⟨t, t.property.1⟩
    have hR : Martingale R (F.intervalFiltration T) P :=
      ⟨fun t => (W.crossCompensated_martingale K K).1 (lift t),
        fun s t h => (W.crossCompensated_martingale K K).2 (lift s) (lift t) h⟩
    have hEq (t : Icc (0 : ℝ) T) :
        (fun ω => (M t ω - z) ^ 2 - K.crossEnergy K t ω) =ᵐ[P] R t :=
      (hMW t t.property).mono fun ω h => by
        change (M t ω - z) ^ 2 - K.crossEnergy K t ω = W.crossCompensated K K t ω
        rw [h, add_sub_cancel_left, WhiteNoise.crossCompensated, pow_two]
    have hAdapt (t : Icc (0 : ℝ) T) : StronglyMeasurable[F.filtration t]
        (fun ω => (M t ω - z) ^ 2 - K.crossEnergy K t ω) :=
      ((((hM t t.property.1).sub_const z).pow_const 2).sub
        (K.measurable_crossEnergy K t)).stronglyMeasurable
    refine ⟨hAdapt, fun s t hst => ?_⟩
    exact (condExp_congr_ae (hEq t)).trans ((hR.condExp_ae_eq hst).trans (hEq s).symm)

  · by_cases hT : 0 ≤ T
    · have he := likelihoodMeasure_continuous_version_positive_ae F.filtration hD hT hD₀
        (hDmean T hT) (V := fun t ω => M t ω / z)
        (fun t _ ω => div_nonneg (le_max_left _ _) hz.le)
        (fun t ht => ((hM t ht.1).div_const z).stronglyMeasurable) hMassDensity
        (fun ω => ((hMC ω).div_const z).continuousOn)
      exact he.mono fun ω hω t ht =>
        (div_pos_iff_of_pos_right hz).mp (hω t ht)
    · exact ae_of_all _ fun ω t ht => (hT (ht.1.trans ht.2)).elim

end SBM
