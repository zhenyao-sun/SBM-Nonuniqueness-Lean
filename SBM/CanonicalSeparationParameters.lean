import SBM.CanonicalRectangleSeparation
import SBM.CanonicalGridRetention
import SBM.NormalizedSourceBump
import SBM.PhysicalBridgeCanonicalNoise
import SBM.SelectionProposalCommonExponent
import SBM.ReplaySourceVanishes

open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped NNReal
open SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionSignedSourceMass SBM.SelectionInitialLocalization SBM.SelectionLimit SBM.SelectionProposalPhysicalMoments

namespace SBM

local instance : MeasurableSpace WeightedProfile := borel _
local instance : BorelSpace WeightedProfile := ⟨rfl⟩
local instance (N : ℕ) : MeasurableSpace (FieldGrid (tentGridSize N)) := borel _
local instance (N : ℕ) : BorelSpace (FieldGrid (tentGridSize N)) := ⟨rfl⟩

set_option maxHeartbeats 4300000 in
/-- One choice of all numerical parameters works for the full dyadic
family, with a fixed positive separation bound on sufficiently fine grids. -/
theorem exists_separated_tentDyadic_parameters :
    ∃ (η : ℕ → ℝ) (hη : ∀ N, 0 < η N), Tendsto η atTop (𝓝 0) ∧
      ∃ (D : ℝ), 0 < D ∧ ∃ (p : ℕ → ProposalParameters) (β K : ℝ),
      (∀ N, (p N).mesh = dyadicRadius N) ∧
      ∃ (w : ℝ → ℝ) (Lw : ℝ≥0) (B : ℝ) (hw : LipschitzWith Lw w),
      (∀ y, 2 < |y| → w y = 0) ∧ ∃ (hunit : (∫ y, w y ^ 2) = 1),
      0 ≤ B ∧ (∀ y, |w y| ≤ B) ∧ (∀ y, 0 ≤ w y) ∧
      ∃ (lower : ℕ → ℝ) (d : ℝ), 0 < d ∧ (∀ᶠ N in atTop, d ≤ lower N) ∧
        ∀ N, CanonicalReplayRectangleLower (D := D) (hη N) N (p N) β K w
          hw.continuous.measurable hunit (lower N) := by
  obtain ⟨ell, hell, C, hC, hEnv, hCompact, hEarly⟩ :=
    exists_physicalProposal_common_exponent_with_early canonicalPhysicalBridgeDrivingLaw
      (d := 3/8) (by norm_num) (by norm_num)
  let β : ℝ := 3-ell
  have hβ₂ : 2 < β := by dsimp [β]; linarith [hell.2]
  have hβ : 0 ≤ β := by linarith
  have hβell : β < 4-2*ell := by dsimp [β]; linarith [hell.2]
  let θ : ℝ := (1/β+1/2)/2
  have hθ₀ : 0 ≤ θ := by dsimp [θ]; positivity
  have hInv : 1/β < 1/2 := (div_lt_div_iff_of_pos_left zero_lt_one (by positivity) (by linarith)).mpr hβ₂
  have hθ₂ : 2*θ < 1 := by dsimp [θ]; linarith
  have hθβ : 1 < θ*β := by
    have hq : (1/β)*β = 1 := div_mul_cancel₀ _ (by linarith : β ≠ 0)
    dsimp only [θ]
    nlinarith only [hq,hβ₂]
  let κ : ℝ := min ((θ*β-1)/2) (1/2)
  have hκ : 0 < κ := lt_min (by linarith) (by norm_num)
  have hκ₁ : κ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hPow : 0 < θ*β-(1+κ) := by
    have h := min_le_left ((θ*β-1)/2) (1/2 : ℝ)
    change κ ≤ _ at h
    linarith
  obtain ⟨w, Lw, B, _, hw, hB, hw₀, hwB, hSupp, hunit, hwi, hwPos⟩ :=
    exists_normalized_smoothSourceBump
  let ξ (N : ℕ) : ℝ := 1/((N:ℝ)+1)
  have hξ (N : ℕ) : 0 < ξ N := by dsimp [ξ]; positivity
  have hξ₀ : Tendsto ξ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let α : ℝ := 1/64
  let γ : ℝ := 1/8
  let b : ℝ := 1/256
  have hb : 0 < b := by norm_num [b]
  have hm (N : ℕ) : 0 < dyadicRadius N := Real.rpow_pos_of_pos (by norm_num) _
  have hq (N : ℕ) : 0 < tentGridStrength N := inv_pos.mpr (Real.sqrt_pos.mpr (hm N))
  let params (c₀ C₀ : ℝ) (N : ℕ) : ProposalParameters :=
    ⟨N,dyadicRadius N,b,c₀,C₀,tentGridStrength N,ell,hm N,hb,hq N⟩
  obtain ⟨c₀,C₀,freq,K,hc₀,hC₀,hfreq,hK,hChoose⟩ :=
    exists_canonical_retained_regularization_diagonal ξ hξ hξ₀ (D := 1) zero_lt_one
      (params 1 2) β 1 (fun _ => rfl) hw (by norm_num : (0 : ℝ) ≤ 2) hSupp hunit hB hwB hw₀
      canonicalPhysicalBridgeDrivingLaw hell hC hb hβ hβell hEnv hCompact hEarly
  let p := params c₀ C₀
  let M := selectedOccupationLower (p 0) w
  let S := selectedOccupationSecond (p 0) w
  have hM : 0 < M := selectedOccupationLower_pos (p 0) w hc₀ hC₀ hwi hw₀ hwPos
  let gain := 2*(Real.sqrt S*Real.sqrt (1+S))
  have hGain : 0 ≤ gain := mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let D := 1+gain/M
  have hD : 0 < D := by dsimp only [D]; positivity
  have hLarge : gain ≤ M*D := by
    have he : gain/M*M = gain := div_mul_cancel₀ _ hM.ne'
    dsimp only [D]
    nlinarith only [he,hM]
  let low := canonicalResponseLow (p 0) D w
  let high := canonicalResponseHigh (p 0) D α γ w
  have hLow : 0 < low := by
    change 0 < tilt D * (M/2)
    unfold tilt
    positivity
  have hHigh : 0 < high := by
    unfold high canonicalResponseHigh
    apply lt_of_lt_of_le ?_ (le_max_left _ _)
    change 0 < 4 * (2 * Real.exp γ * localizationConstant γ + 1) / ((2*low/2)^2/12)
    have hLoc : 0 ≤ localizationConstant γ := by unfold localizationConstant; positivity
    positivity
  let Ls := canonicalResponseSourceBound β K
  have hLs : 0 ≤ Ls := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) (le_max_left _ _)
  obtain ⟨c,cuto,delay,hc,hcuto,hDelay,hDelay',hProtocol⟩ :=
    exists_selected_cell_response (b := γ/16) (α := 2*α) (β := β) (low := low) (high := high) (Ls := Ls)
      (by norm_num [γ]) (by norm_num [α]) (by norm_num [α]) hθ₀ hθ₂ hκ hκ₁ hPow hLow hHigh hLs
  have hHeat : 0 < selectedHeatLower (p 0) := by
    unfold selectedHeatLower
    change 0 < (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-4) * c₀
    positivity
  let cut := min cuto (selectedHeatLower (p 0)/8)
  have hcut : 0 < cut := lt_min hcuto (by positivity)
  let δ (N : ℕ) := Real.sqrt (dyadicRadius N)*cut
  obtain ⟨η,hη,hη₀,hReg,hRetained⟩ :=
    hChoose δ (fun N => mul_pos (Real.sqrt_pos.mpr (hm N)) hcut)
  let d := canonicalRectangleSeparationConstant low high c κ delay * (freq/8)
  have hd : 0 < d := mul_pos (canonicalRectangleSeparationConstant_pos hLow hHigh hc hDelay) (by positivity)
  let lower (N : ℕ) := if 3 ≤ N ∧ dyadicRadius N < delay then d else 0
  refine ⟨η,hη,hη₀,D,hD,p,β,K,fun _ => rfl,w,Lw,B,hw,hSupp,hunit,hB,hwB,hw₀,lower,d,hd,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 3, tendsto_dyadicRadius_zero.eventually (gt_mem_nhds hDelay)] with N hN hNm
    have h : 3 ≤ N ∧ dyadicRadius N < delay := ⟨hN,hNm⟩
    exact le_of_eq (if_pos h).symm
  · intro N
    by_cases h : 3 ≤ N ∧ dyadicRadius N < delay
    · rw [show lower N = d from if_pos h]
      have hN : 2 ≤ N := by omega
      have hCut : η N/Real.sqrt (dyadicRadius N) ≤ cut := by
        apply (div_le_iff₀ (Real.sqrt_pos.mpr (hm N))).2
        exact (hReg N).le.trans_eq (mul_comm _ _)
      obtain ⟨_,_,hRet,_⟩ := hRetained N h.1
      apply canonical_replay_rectangle_separation (hη N) N hN (p N) (β := β) (K := K)
        (α := α) (γ := γ) (θ := θ) (κ := κ) (c := c) (delay := delay) (freq := freq/8)
        rfl hθ₀ hc hDelay hDelay' h.2 hw.continuous.measurable hunit hLow hHigh ?_ hRet
      intro j
      exact canonical_actual_selected_slot_response (hη N) hD N hN (p N)
        hβ hK.le (by linarith) rfl le_rfl hc₀ hC₀ (by norm_num [p,params,b])
        (by norm_num [α]) (by norm_num [p,params,b,α]) (by norm_num [γ]) le_rfl
        hDelay hDelay' h.2 (hCut.trans (min_le_left _ _)) hwi hw.continuous.measurable hw₀ hwPos
        hSupp hB hwB hunit (hCut.trans (min_le_right _ _)) hLarge
        (hProtocol _) j
    · rw [show lower N = 0 from if_neg h]
      exact canonicalReplayRectangleLower_zero (hη N) N (p N) β K w hw.continuous.measurable hunit

end SBM
