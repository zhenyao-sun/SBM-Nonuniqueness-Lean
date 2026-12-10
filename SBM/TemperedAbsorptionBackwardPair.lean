import SBM.TemperedBackwardMartingale
import SBM.ClampedTemperedPathTests
import SBM.SelectionBackwardLocalization

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
open SBM.SelectionBackwardLocalization

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

set_option maxHeartbeats 1500000 in
/-- The actual nonnegative backward absorption test provides all the
continuous, adapted and stopped-mesh inputs for its scalar exponential. -/
theorem HasTentPointwiseMildEquations.exists_absorption_backwardPair
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M C : ℝ} (h : BackwardAbsorptionLogLaplaceTest f G T M)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hEnv : ∀ t ∈ Icc 0 T, ∀ x, G (t, x) ≤ C * Real.exp (-|x|)) :
    ∃ p : BackwardPair μ.completion (clampedTemperedLimitFiltration μ T) T,
      (∀ t q, 0 ≤ p.X t q ∧ p.Y t q = 1) ∧
      (∀ t ∈ Icc 0 T, p.X t =ᵐ[μ.completion] fun q => ∫ x, G (t, x) * tentLimitField μ j q t x) ∧
      (p.X 0 =ᵐ[μ.completion] fun _ => ∫ x, G (0, x) * tent x) ∧
      (∀ t, MemLp (p.M t) 2 μ.completion ∧ MemLp (p.N t) 2 μ.completion) ∧
      (∃ K ≥ (0 : ℝ), ∀ᵐ q ∂μ.completion, |p.X 0 q| ≤ K ∧ |p.Y 0 q| ≤ K ∧ p.E 0 q ≤ K) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let Ω := TemperedLimitSample μ
  let ℱ := clampedTemperedLimitFiltration μ T
  let F := temperedLimitBasis μ
  let r := clampTime T
  have hr (t : ℝ) : r t ∈ Icc 0 T := clampTime_mem_Icc hT t
  have hrMono := monotone_clampTime T
  have hrEq (t : ℝ) (ht : t ∈ Icc 0 T) : r t = t := clampTime_eq_self ht
  let G₂ (z : ℝ × ℝ) := G z ^ 2
  let Q (z : ℝ × ℝ) := C ^ 2 * Real.exp (-|z.2|)
  let X := clampedPositivePairing μ j T G
  let a (q : Ω) (t : ℝ) := clampedPositivePairing μ j T G₂ t q
  let A (t : ℝ) (q : Ω) := ∫ s in 0..r t, a q s
  let E := clampedPositivePairing μ j T Q
  let N (t : ℝ) (q : Ω) := X t q - X 0 q - A t q / 2
  have hG₀ (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : 0 ≤ G (t, x) :=
    (h.nonneg_bounded (t, x) ⟨ht, mem_univ _⟩).1
  have hGd (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : |G (t, x)| ≤ C * Real.exp (-|x|) :=
    (abs_of_nonneg (hG₀ t ht x)).trans_le (hEnv t ht x)
  have hG₂ : ContinuousOn G₂ (Icc 0 T ×ˢ (univ : Set ℝ)) := h.spatial.value_continuous.pow 2
  have hQ : ContinuousOn Q (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    (show Continuous Q from by unfold Q; fun_prop).continuousOn
  have hG₂Q (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : G₂ (t, x) ≤ Q (t, x) := by
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hGd t ht x) 2
    rw [sq_abs, mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by
      rw [pow_two]; exact mul_le_of_le_one_right (Real.exp_nonneg _) he) (sq_nonneg C))
  have hG₂d (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : |G₂ (t, x)| ≤ C ^ 2 * Real.exp (-|x|) :=
    (abs_of_nonneg (sq_nonneg _)).trans_le (hG₂Q t ht x)
  have hQd (t : ℝ) (_ : t ∈ Icc 0 T) (x : ℝ) : |Q (t, x)| ≤ C ^ 2 * Real.exp (-|x|) :=
    (abs_of_nonneg (mul_nonneg (sq_nonneg C) (Real.exp_nonneg _))).le
  have hXcont (q : Ω) := (regular_clampedPositivePairing μ j hT h.spatial.value_continuous hC hGd q).2
  have hac (q : Ω) := (regular_clampedPositivePairing μ j hT hG₂ (sq_nonneg C) hG₂d q).2
  have hEreg (q : Ω) := regular_clampedPositivePairing μ j hT hQ (sq_nonneg C) hQd q
  have hAc (q : Ω) : Continuous (fun t => A t q) :=
    (intervalIntegral.continuous_primitive (μ := volume) (fun s t => (hac q).intervalIntegrable s t) 0).comp
      (continuous_clampTime T)
  have hXm (t : ℝ) : Measurable[ℱ t] (X t) :=
    measurable_clampedPositivePairing μ j hT h.spatial.value_continuous t
  have hAm (t : ℝ) : Measurable[ℱ t] (A t) := measurable_integral_clampedPositivePairing μ j hT hG₂ t
  have hX0m (t : ℝ) : Measurable[ℱ t] (X 0) := by
    change Measurable[F.filtration (r t)] (X 0)
    have he : r 0 = 0 := hrEq 0 ⟨le_rfl, hT⟩
    have hXm₀ := hXm 0
    change Measurable[F.filtration (r 0)] (X 0) at hXm₀
    rw [he] at hXm₀
    exact hXm₀.mono (F.filtration.mono (hr t).1) le_rfl
  have hNm (t : ℝ) : Measurable[ℱ t] (N t) := ((hXm t).sub (hX0m t)).sub ((hAm t).div_const 2)
  obtain ⟨k, _, hMart, hSq, hPair⟩ := hMild.tentLimit_absorption_martingale j hNonneg h hT
    (integrable_exp_neg_abs_real.const_mul C) hEnv
  have hEq := ae_tentLimitField_eq μ j hInit
  have hXAE (t : ℝ) (ht : t ∈ Icc 0 T) :
      X t =ᵐ[μ.completion] fun q => ∫ x, G (t, x) * tentLimitField μ j q t x := by
    filter_upwards [hEq, hNonneg] with q he hn
    unfold X clampedPositivePairing
    rw [clampTime_eq_self ht]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change G (t, x) * max 0 ((temperedJointField j q).testedValue t x) = G (t, x) * tentLimitField μ j q t x
      rw [he t ht.1 x, max_eq_right (hn t ht.1 x)]
  have hX₀ : X 0 =ᵐ[μ.completion] fun _ => ∫ x, G (0, x) * tent x := by
    filter_upwards [hXAE 0 ⟨le_rfl, hT⟩] with q hq
    simpa only [tentLimitField, lt_irrefl, if_false, le_refl, if_true] using hq
  have hAAE (t : ℝ) : A t =ᵐ[μ.completion] k.crossEnergy k (r t) := by
    filter_upwards [hEq, hNonneg, (hPair (r t) (hr t)).2] with q he hn hq
    rw [hq]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (hr t).1]
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (hr t).2⟩
    change (∫ x, G₂ (r s, x) * max 0 ((temperedJointField j q).testedValue (r s) x)) = _
    rw [hrEq s hsT]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change G (s, x) ^ 2 * max 0 ((temperedJointField j q).testedValue s x) =
        G (s, x) ^ 2 * tentLimitField μ j q s x
      rw [he s hs.1 x, max_eq_right (hn s hs.1 x)]
  have hNAE (t : ℝ) : N t =ᵐ[μ.completion] W.walshProcess k (r t) := by
    filter_upwards [hXAE (r t) (hr t), hX₀, hAAE t, (hPair (r t) (hr t)).1] with q hx hx₀ hA hp
    have hId : X (r t) q = X t q := by
      unfold X clampedPositivePairing
      rw [clampTime_eq_self (hr t)]
    change X t q - X 0 q - A t q / 2 = W.walshProcess k (r t) q
    rw [← hId, hx, hx₀, hA, hp]
    ring
  have hN : Martingale N ℱ μ.completion := by
    refine ⟨fun t => (hNm t).stronglyMeasurable, ?_⟩
    intro s t hst
    change μ.completion[N t | F.filtration (r s)] =ᵐ[μ.completion] N s
    exact (condExp_congr_ae (hNAE t)).trans
      ((hMart.2 _ _ (hrMono hst)).trans (hNAE s).symm)
  have hSq' : Martingale (fun t q => N t q ^ 2 - A t q) ℱ μ.completion := by
    refine ⟨fun t => (((hNm t).pow_const 2).sub (hAm t)).stronglyMeasurable, ?_⟩
    intro s t hst
    let toPos (s : ℝ) : ℝ≥0 := ⟨r s, (hr s).1⟩
    have he (s : ℝ) : (fun q => N s q ^ 2 - A s q) =ᵐ[μ.completion]
        fun q => W.walshProcess k (toPos s) q ^ 2 - k.crossEnergy k (toPos s) q := by
      filter_upwards [hNAE s, hAAE s] with q hq hqa
      simp [toPos, hq, hqa]
    have hs : toPos s ≤ toPos t := hrMono hst
    exact (condExp_congr_ae (he t)).trans ((hSq.2 (toPos s) (toPos t) hs).trans (he s).symm)
  have hAdec (t : ℝ) (ht : t ∈ Icc 0 T) (q : Ω) : A t q = ∫ s in 0..t, a q s := by
    unfold A
    rw [hrEq t ht]
  have hEn (q : Ω) : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      a q t ∈ Icc 0 (E t q) ∧ |(0 : ℝ)| ≤ E t q := by
    refine ae_of_all _ fun t => ?_
    have hNon : 0 ≤ a q t := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (le_max_left _ _)
    have hMajor : a q t ≤ E t q := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (le_max_left _ _)
      · exact (hEreg q).1 t
      · exact ae_of_all _ fun x => mul_le_mul_of_nonneg_right (hG₂Q (r t) (hr t) x) (le_max_left _ _)
    exact ⟨⟨hNon, hMajor⟩, by simpa using hNon.trans hMajor⟩
  let p : BackwardPair μ.completion ℱ T :=
    { X := X
      Y := fun _ _ => 1
      E := E
      M := N
      N := fun _ _ => 0
      A := A
      C := fun _ _ => 0
      a := a
      c := fun _ _ => 0
      X_adapted := fun t => (hXm t).stronglyMeasurable
      Y_adapted := fun _ => stronglyMeasurable_const
      E_adapted := fun t => (measurable_clampedPositivePairing μ j hT hQ t).stronglyMeasurable
      X_continuous := hXcont
      Y_continuous := fun _ => continuous_const
      E_continuous := fun q => (hEreg q).2
      M_continuous := fun q => ((hXcont q).sub continuous_const).sub ((hAc q).div_const 2)
      N_continuous := fun _ => continuous_const
      A_continuous := hAc
      C_continuous := fun _ => continuous_const
      M_martingale := hN
      N_martingale := martingale_const ℱ μ.completion 0
      square_martingale := hSq'
      cross_martingale := by simpa using martingale_const ℱ μ.completion (0 : ℝ)
      a_measurable := fun q => (hac q).measurable
      c_measurable := fun _ => measurable_const
      a_integrable := fun q => (hac q).intervalIntegrable 0 T
      c_integrable := fun _ => intervalIntegrable_const
      envelope := hEn
      A_primitive := hAdec
      C_primitive := fun _ _ _ => by simp
      X_decomposition := fun _ _ _ => by dsimp [N]; ring
      Y_decomposition := fun _ _ _ => by simp }
  refine ⟨p, fun t q => ⟨integral_nonneg (fun x => mul_nonneg (hG₀ _ (hr t) x) (le_max_left _ _)), rfl⟩,
    hXAE, hX₀, (fun t =>
      ⟨(memLp_congr_ae (hNAE t)).mpr (W.memLp_walshProcess k (r t)), memLp_const 0⟩), ?_⟩
  let K := |∫ x, G (0, x) * tent x| + 1 + |∫ x, Q (0, x) * tent x|
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hX₀, hEq, hNonneg] with q hx he hn
  have hEqE : E 0 q = ∫ x, Q (0, x) * tent x := by
    unfold E clampedPositivePairing
    rw [clampTime_eq_self (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change Q (0, x) * max 0 ((temperedJointField j q).testedValue 0 x) = Q (0, x) * tent x
      rw [max_eq_right (hn 0 le_rfl x), ← he 0 le_rfl x]
      simp [tentLimitField]
  dsimp only [p]
  rw [hx, hEqE]
  dsimp only [K]
  refine ⟨?_, ?_, ?_⟩
  · linarith [abs_nonneg (∫ x, Q (0, x) * tent x)]
  · rw [abs_one]
    linarith [abs_nonneg (∫ x, G (0, x) * tent x), abs_nonneg (∫ x, Q (0, x) * tent x)]
  · linarith [abs_nonneg (∫ x, G (0, x) * tent x), le_abs_self (∫ x, Q (0, x) * tent x)]

end SBM
