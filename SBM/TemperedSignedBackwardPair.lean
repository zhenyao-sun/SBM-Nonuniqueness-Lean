import SBM.TemperedSignedBackwardMartingale
import SBM.ClampedTemperedPathTests
import SBM.SelectionBackwardLocalization

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
open SBM.SelectionBackwardLocalization

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

private theorem abs_clampedPositivePairing_le (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) {T : ℝ} (hT : 0 ≤ T) {F Q : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hQ : ContinuousOn Q (Icc 0 T ×ˢ (univ : Set ℝ)))
    {C : ℝ} (hC : 0 ≤ C)
    (hFb : ∀ s ∈ Icc 0 T, ∀ x, |F (s, x)| ≤ C * Real.exp (-|x|))
    (hQb : ∀ s ∈ Icc 0 T, ∀ x, |Q (s, x)| ≤ C * Real.exp (-|x|))
    (h : ∀ s ∈ Icc 0 T, ∀ x, |F (s, x)| ≤ Q (s, x))
    (t : ℝ) (q : TemperedLimitSample μ) :
    |clampedPositivePairing μ j T F t q| ≤ clampedPositivePairing μ j T Q t q := by
  apply abs_integral_le_integral_abs.trans
  apply integral_mono
  · exact ((regular_clampedPositivePairing μ j hT hF hC hFb q).1 t).abs
  · exact (regular_clampedPositivePairing μ j hT hQ hC hQb q).1 t
  · intro x
    change |F (clampTime T t, x) * max 0 ((temperedJointField j q).testedValue (clampTime T t) x)| ≤ _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ max 0 ((temperedJointField j q).testedValue (clampTime T t) x) from le_max_left _ _)]
    exact mul_le_mul_of_nonneg_right (h _ (clampTime_mem_Icc hT t) x) (le_max_left _ _)

set_option maxHeartbeats 1700000 in
/-- The two signed backward pairings on the actual tent limit yield
continuous versions of both Walsh martingales and their exact square
and mixed compensators in the clamped joint filtration. -/
theorem HasTentPointwiseMildEquations.exists_signed_backwardPair
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {G H : ℝ × ℝ → ℝ} {T C D : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hG : SignedBackwardHeatTest G (fun p => G p ^ 2 / 2) T C D)
    (hH : SignedBackwardHeatTest H (G * H) T C D)
    (hH₀ : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ H (t, x)) :
    ∃ p : BackwardPair μ.completion (clampedTemperedLimitFiltration μ T) T,
      (∀ t q, 0 ≤ p.Y t q) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ q ∂μ.completion,
        p.X t q = (∫ x, G (t, x) * tentLimitField μ j q t x) ∧
        p.Y t q = ∫ x, H (t, x) * tentLimitField μ j q t x) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let Ω := TemperedLimitSample μ
  let F := temperedLimitBasis μ
  let ℱ := clampedTemperedLimitFiltration μ T
  let r := clampTime T
  have hr (t : ℝ) : r t ∈ Icc 0 T := clampTime_mem_Icc hT t
  have hrEq (t : ℝ) (ht : t ∈ Icc 0 T) : r t = t := clampTime_eq_self ht
  have hrMono := monotone_clampTime T
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  let G₂ (z : ℝ × ℝ) := G z ^ 2
  let GH := G * H
  let Q (z : ℝ × ℝ) := (2 * D) * Real.exp (-|z.2|)
  let J := clampedPositivePairing μ j T
  let X := J G
  let Y := J H
  let E := J Q
  let a (q : Ω) (t : ℝ) := J G₂ t q
  let c (q : Ω) (t : ℝ) := J GH t q
  let A (t : ℝ) (q : Ω) := ∫ s in 0..r t, a q s
  let B (t : ℝ) (q : Ω) := ∫ s in 0..r t, c q s
  let M (t : ℝ) (q : Ω) := X t q - X 0 q - A t q / 2
  let N (t : ℝ) (q : Ω) := Y t q - Y 0 q - B t q
  have hG₂ : ContinuousOn G₂ (Icc 0 T ×ˢ (univ : Set ℝ)) := hG.test_continuous.pow 2
  have hQ : ContinuousOn Q (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    (show Continuous Q from by unfold Q; fun_prop).continuousOn
  have hQ₀ (z : ℝ × ℝ) : 0 ≤ Q z := by unfold Q; positivity
  have hQb (t : ℝ) (_ : t ∈ Icc 0 T) (x : ℝ) : |Q (t, x)| ≤ (2 * D) * Real.exp (-|x|) :=
    (abs_of_nonneg (hQ₀ _)).le
  have hG₂b (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : |G₂ (t, x)| ≤ (2 * D) * Real.exp (-|x|) := by
    have he := hG.drift_bound t ht x
    rw [abs_of_nonneg (by positivity)] at he
    change |G (t, x) ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [he]
  have hGHb (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : |GH (t, x)| ≤ (2 * D) * Real.exp (-|x|) :=
    (hH.drift_bound t ht x).trans (mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.exp_nonneg _))
  have hDc : 0 ≤ 2 * D := by positivity
  have hXc (q : Ω) := (regular_clampedPositivePairing μ j hT hG.test_continuous hC hG.test_bound q).2
  have hYc (q : Ω) := (regular_clampedPositivePairing μ j hT hH.test_continuous hC hH.test_bound q).2
  have hEc (q : Ω) := (regular_clampedPositivePairing μ j hT hQ hDc hQb q).2
  have hac (q : Ω) := (regular_clampedPositivePairing μ j hT hG₂ hDc hG₂b q).2
  have hcc (q : Ω) := (regular_clampedPositivePairing μ j hT hH.drift_continuous hDc hGHb q).2
  have hAc (q : Ω) : Continuous (fun t => A t q) :=
    (intervalIntegral.continuous_primitive (μ := volume) (fun s t => (hac q).intervalIntegrable s t) 0).comp
      (continuous_clampTime T)
  have hBc (q : Ω) : Continuous (fun t => B t q) :=
    (intervalIntegral.continuous_primitive (μ := volume) (fun s t => (hcc q).intervalIntegrable s t) 0).comp
      (continuous_clampTime T)
  have hXm (t : ℝ) : Measurable[ℱ t] (X t) :=
    measurable_clampedPositivePairing μ j hT hG.test_continuous t
  have hYm (t : ℝ) : Measurable[ℱ t] (Y t) :=
    measurable_clampedPositivePairing μ j hT hH.test_continuous t
  have hAm (t : ℝ) : Measurable[ℱ t] (A t) := measurable_integral_clampedPositivePairing μ j hT hG₂ t
  have hBm (t : ℝ) : Measurable[ℱ t] (B t) :=
    measurable_integral_clampedPositivePairing μ j hT hH.drift_continuous t
  have hInitial (t : ℝ) : ℱ 0 ≤ ℱ t := by
    change F.filtration (r 0) ≤ F.filtration (r t)
    rw [hrEq 0 h₀]
    exact F.filtration.mono (hr t).1
  have hMm (t : ℝ) : Measurable[ℱ t] (M t) :=
    ((hXm t).sub ((hXm 0).mono (hInitial t) le_rfl)).sub ((hAm t).div_const 2)
  have hNm (t : ℝ) : Measurable[ℱ t] (N t) :=
    ((hYm t).sub ((hYm 0).mono (hInitial t) le_rfl)).sub (hBm t)
  obtain ⟨k, hk, hMk, hX⟩ := hMild.tentLimit_signed_backward_martingale j hNonneg hG hT hC hD
  obtain ⟨l, hl, hMl, hY⟩ := hMild.tentLimit_signed_backward_martingale j hNonneg hH hT hC hD
  have hField := ae_tentLimitField_eq μ j hInit
  have hPair (F : ℝ × ℝ → ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      J F t =ᵐ[μ.completion] fun q => ∫ x, F (t, x) * tentLimitField μ j q t x := by
    filter_upwards [hField, hNonneg] with q he hn
    unfold J clampedPositivePairing
    rw [clampTime_eq_self ht]
    simp_rw [max_eq_right (hn t ht.1 _), he t ht.1]
  have hPrimitive (F : ℝ × ℝ → ℝ) (t : ℝ) :
      (fun q : Ω => ∫ s in 0..r t, J F s q) =ᵐ[μ.completion]
        fun q => ∫ s in 0..r t, ∫ x, F (s, x) * tentLimitField μ j q s x := by
    filter_upwards [hField, hNonneg] with q he hn
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (hr t).1]
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (hr t).2⟩
    change (∫ x, F (r s, x) * max 0 ((temperedJointField j q).testedValue (r s) x)) = _
    rw [hrEq s hsT]
    simp_rw [max_eq_right (hn s hs.1 _), he s hs.1]
  have hAa (t : ℝ) : A t =ᵐ[μ.completion] k.crossEnergy k (r t) := by
    refine (hPrimitive G₂ t).trans ?_
    simpa only [G₂, pow_two] using (tentLimit_crossEnergy_of_backward_tests j hNonneg k k hk hk (hr t)).symm
  have hBa (t : ℝ) : B t =ᵐ[μ.completion] k.crossEnergy l (r t) :=
    (hPrimitive GH t).trans (tentLimit_crossEnergy_of_backward_tests j hNonneg k l hk hl (hr t)).symm
  have hInitPair (F : ℝ × ℝ → ℝ) :
      J F 0 =ᵐ[μ.completion] fun _ => ∫ x, F (0, x) * tent x := by
    filter_upwards [hPair F 0 h₀] with q he
    simpa only [tentLimitField, lt_irrefl, if_false, le_refl, if_true] using he
  have hClamp (F : ℝ × ℝ → ℝ) (t : ℝ) (q : Ω) : J F (r t) q = J F t q := by
    unfold J clampedPositivePairing
    rw [clampTime_eq_self (hr t)]
  have hMa (t : ℝ) : M t =ᵐ[μ.completion] W.walshProcess k (r t) := by
    filter_upwards [hPair G (r t) (hr t), hInitPair G, hPrimitive G₂ t, hX (r t) (hr t)]
      with q hxt hx₀ ha hx
    change J G t q - J G 0 q - (∫ s in 0..r t, J G₂ s q) / 2 = _
    rw [← hClamp G t q, hxt, hx₀, ha, hx]
    have hHalf : (∫ s in 0..r t, ∫ x, (G (s, x) ^ 2 / 2) * tentLimitField μ j q s x) =
        (∫ s in 0..r t, ∫ x, G₂ (s, x) * tentLimitField μ j q s x) / 2 := by
      simp only [G₂, div_eq_mul_inv]
      simp_rw [mul_right_comm (_ ^ 2) ((2 : ℝ)⁻¹), integral_mul_const,
        intervalIntegral.integral_mul_const]
    rw [hHalf]
    ring
  have hNa (t : ℝ) : N t =ᵐ[μ.completion] W.walshProcess l (r t) := by
    filter_upwards [hPair H (r t) (hr t), hInitPair H, hPrimitive GH t, hY (r t) (hr t)]
      with q hyt hy₀ hc hy
    change J H t q - J H 0 q - (∫ s in 0..r t, J GH s q) = _
    rw [← hClamp H t q, hyt, hy₀, hc, hy]
    ring
  have hMart {S : ℝ → Ω → ℝ} {g : PredictableL2 F}
      (hSm : ∀ t, Measurable[ℱ t] (S t))
      (hSa : ∀ t, S t =ᵐ[μ.completion] W.walshProcess g (r t))
      (hMg : Martingale (W.walshProcess g) F.filtration μ.completion) :
      Martingale S ℱ μ.completion := by
    refine ⟨fun t => (hSm t).stronglyMeasurable, ?_⟩
    intro s t hst
    exact (condExp_congr_ae (hSa t)).trans ((hMg.2 _ _ (hrMono hst)).trans (hSa s).symm)
  have hCross {S R Z : ℝ → Ω → ℝ} {g h : PredictableL2 F}
      (hSm : ∀ t, Measurable[ℱ t] (S t)) (hRm : ∀ t, Measurable[ℱ t] (R t))
      (hZm : ∀ t, Measurable[ℱ t] (Z t))
      (hSa : ∀ t, S t =ᵐ[μ.completion] W.walshProcess g (r t))
      (hRa : ∀ t, R t =ᵐ[μ.completion] W.walshProcess h (r t))
      (hZa : ∀ t, Z t =ᵐ[μ.completion] g.crossEnergy h (r t)) :
      Martingale (fun t q => S t q * R t q - Z t q) ℱ μ.completion := by
    refine ⟨fun t => (((hSm t).mul (hRm t)).sub (hZm t)).stronglyMeasurable, ?_⟩
    intro s t hst
    let p (t : ℝ) : ℝ≥0 := ⟨r t, (hr t).1⟩
    have he (t : ℝ) : (fun q => S t q * R t q - Z t q) =ᵐ[μ.completion]
        W.crossCompensated g h (p t) := by
      filter_upwards [hSa t, hRa t, hZa t] with q hs hr hz
      simp only [WhiteNoise.crossCompensated, p, NNReal.coe_mk, hs, hr, hz]
    have hp : p s ≤ p t := hrMono hst
    exact (condExp_congr_ae (he t)).trans
      (((W.crossCompensated_martingale g h).2 (p s) (p t) hp).trans (he s).symm)
  have hEn (q : Ω) : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      a q t ∈ Icc 0 (E t q) ∧ |c q t| ≤ E t q := by
    refine ae_of_all _ fun t => ?_
    have ha₀ : 0 ≤ a q t := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (le_max_left _ _)
    refine ⟨⟨ha₀, ?_⟩, ?_⟩
    · rw [← abs_of_nonneg ha₀]
      exact abs_clampedPositivePairing_le μ j hT hG₂ hQ hDc hG₂b hQb hG₂b t q
    · exact abs_clampedPositivePairing_le μ j hT hH.drift_continuous hQ hDc hGHb hQb hGHb t q
  let p : BackwardPair μ.completion ℱ T :=
    { X := X
      Y := Y
      E := E
      M := M
      N := N
      A := A
      C := B
      a := a
      c := c
      X_adapted := fun t => (hXm t).stronglyMeasurable
      Y_adapted := fun t => (hYm t).stronglyMeasurable
      E_adapted := fun t => (measurable_clampedPositivePairing μ j hT hQ t).stronglyMeasurable
      X_continuous := hXc
      Y_continuous := hYc
      E_continuous := hEc
      M_continuous := fun q => ((hXc q).sub continuous_const).sub ((hAc q).div_const 2)
      N_continuous := fun q => ((hYc q).sub continuous_const).sub (hBc q)
      A_continuous := hAc
      C_continuous := hBc
      M_martingale := hMart hMm hMa hMk
      N_martingale := hMart hNm hNa hMl
      square_martingale := by simpa only [pow_two] using hCross hMm hMm hAm hMa hMa hAa
      cross_martingale := hCross hMm hNm hBm hMa hNa hBa
      a_measurable := fun q => (hac q).measurable
      c_measurable := fun q => (hcc q).measurable
      a_integrable := fun q => (hac q).intervalIntegrable 0 T
      c_integrable := fun q => (hcc q).intervalIntegrable 0 T
      envelope := hEn
      A_primitive := fun t ht _ => by unfold A; rw [hrEq t ht]
      C_primitive := fun t ht _ => by unfold B; rw [hrEq t ht]
      X_decomposition := fun _ _ _ => by dsimp [M]; ring
      Y_decomposition := fun _ _ _ => by dsimp [N]; ring }
  exact ⟨p, fun t q => integral_nonneg (fun x => mul_nonneg (hH₀ _ (hr t) x) (le_max_left _ _)),
    fun t ht => (hPair G t ht).and (hPair H t ht)⟩

end SBM
