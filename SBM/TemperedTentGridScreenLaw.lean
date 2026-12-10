import SBM.TemperedTentGridFieldLaw
import SBM.TemperedSignedScreenLaw
import SBM.SelectionPhysicalScreenMoment
import SBM.SelectionTerminalScreenLimit

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionScreenInitialEnvelope
open SBM.SelectionPhysicalScreenMoment SBM.SelectionPhysicalScreenPerturbation
open SBM.SelectionProposalPhysicalMoments SBM.SelectionTerminalScreenLimit

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] fieldValue TemperedPathSpace.testedValue
variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable {N : ℕ} [MeasurableSpace (FieldGrid (tentGridSize N))]
  [BorelSpace (FieldGrid (tentGridSize N))]

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
  [MeasurableSpace (FieldGrid (tentGridSize N))] [BorelSpace (FieldGrid (tentGridSize N))] in
theorem tentGridTime_bounds (hN : 2 ≤ N) (i : Fin (tentGridSize N)) :
    tentGridTime N i ∈ Icc 1 2 := by
  have hnorm := dyadic_grid_normalization N hN
  have hidx : (i.val : ℝ) ≤ (tentGridSize N : ℝ) := by exact_mod_cast i.isLt.le
  have hm : 0 ≤ dyadicRadius N := Real.rpow_nonneg (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hidx hm
  have hn : (tentGridSize N : ℝ) * dyadicRadius N = 1/4 := hnorm
  change 1 ≤ 1 + 4 * (i.val : ℝ) * dyadicRadius N ∧ 1 + 4 * (i.val : ℝ) * dyadicRadius N ≤ 2
  exact ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg i.val)) hm),
    by nlinarith only [hmul, hn]⟩

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem dyadicRadius_antitone' : Antitone dyadicRadius := by
  intro i j hij
  unfold dyadicRadius
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hij))

set_option maxHeartbeats 1500000 in
/-- The actual tent grid satisfies both screen-moment bounds using a
single physical tilt and the common spectral exponent. -/
theorem HasTentPointwiseMildEquations.tentGrid_screenLaw
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (L : PhysicalBridgeDrivingLaw ν)
    {ell C b tilt A ζ : ℝ} (hell : 0 ≤ ell) (hC : 0 ≤ C) (hb : 0 < b)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hζ : 0 < ζ)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hN : 2 ≤ N)
    (hPert : ∀ (usePrefix : Bool) (k : ℕ) {q c : ℝ}, 0 < q → (q⁻¹)^2 ≤ dyadicRadius k →
      ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit q c V →
      ∃ H, IsPhysicalScreenPerturbation V H
        (if usePrefix then prefixTest b k c else gaussianTest b (dyadicRadius k) c)
        (dyadicRadius k) (if usePrefix then 0 else ζ) c tilt A) :
    let E := C * (∫ y, tent y) * Real.exp (A * tilt * (∫ y, tent y) + A * tilt / ζ)
    let D := (A * tilt) * Real.log 3
    TentGridScreenLaw (temperedTentGridLaw μ N j) ell b tilt E D := by
  let Ω := TemperedLimitSample μ
  let Z : Ω → FieldGrid (tentGridSize N) := temperedTentGrid N j ∘ (id : Ω → TemperedJointLawSpace)
  let Q := temperedTentGridLaw μ N j
  let q := tentGridStrength N
  let E := C * (∫ y, tent y) * Real.exp (A * tilt * (∫ y, tent y) + A * tilt / ζ)
  let D := (A * tilt) * Real.log 3
  have hZm : Measurable Z := measurable_temperedTentGrid_completed μ N j
  have hValues := ae_fieldValue_temperedTentGrid j N hInit hNonneg
  have hRadius (k : ℕ) : 0 < dyadicRadius k := Real.rpow_pos_of_pos (by norm_num) _
  have hq : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr (hRadius N))
  have hqR (k : ℕ) (hk : k ≤ N) : (q⁻¹) ^ 2 ≤ dyadicRadius k := by
    change ((Real.sqrt (dyadicRadius N))⁻¹)⁻¹ ^ 2 ≤ _
    rw [inv_inv, Real.sq_sqrt (hRadius N).le]
    exact dyadicRadius_antitone' hk
  have hTentI := continuous_tent.integrable_of_hasCompactSupport (μ := volume) tent_hasCompactSupport
  have hOne (usePrefix : Bool) (k : ℕ) (hk : k ≤ N) (i : Fin (tentGridSize N)) (x : ℝ) :
      (∫⁻ w, ENNReal.ofReal (baseDensity q ell (w i) x *
        Real.exp (tilt * if usePrefix then ∑ z ∈ Finset.range (k + 1),
          gaussianAverage b (dyadicRadius z) (w i) x else gaussianAverage b (dyadicRadius k) (w i) x)) ∂Q)
      ≤ ENNReal.ofReal (E * Real.exp (if usePrefix then D * (k + 1) else 0)) := by
    let t := tentGridTime N i
    let G := if usePrefix then prefixTest b k x else gaussianTest b (dyadicRadius k) x
    let ζ' := if usePrefix then (0 : ℝ) else ζ
    have hζ' : 0 ≤ ζ' := by cases usePrefix <;> simp [ζ', hζ.le]
    have ht := tentGridTime_pos N i
    have htB := tentGridTime_bounds hN i
    obtain ⟨V, hV⟩ := exists_isPointSourceLimit hq.le x
    obtain ⟨H, hH⟩ := hPert usePrefix k hq (hqR k hk) hV
    have hTest : ∃ B ≥ (0 : ℝ), Continuous G ∧ (∀ y, 0 ≤ G y) ∧
        ∀ y, G y ≤ B * Real.exp (-b * (y - x)^2) := by
      cases usePrefix
      · have hk₁ : dyadicRadius k ≤ 1 := by
          unfold dyadicRadius
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))
        exact ⟨(dyadicRadius k)⁻¹, inv_nonneg.mpr (hRadius k).le,
          gaussian_screen_terminal_envelope hb (hRadius k) hk₁ x⟩
      · exact prefix_screen_terminal_envelope hb k x
    obtain ⟨B, hB, hGc, hG₀, hGb⟩ := hTest
    let R (w : WeightedProfile) := ENNReal.ofReal
      (baseDensity q ell w x * Real.exp (tilt * ∫ y, G y * fieldValue w y))
    have hRm : Measurable R :=
      (((continuous_baseDensity q ell).comp (continuous_id.prodMk (continuous_const (y := x)))).measurable.mul
        (((measurable_profilePairing hGc.measurable).const_mul tilt).exp)).ennreal_ofReal
    have hEval : Measurable (fun w : FieldGrid (tentGridSize N) => w i) :=
      (continuous_apply i).measurable
    have hZi : Measurable (fun ω => Z ω i) := hEval.comp hZm
    have hSigned := (hMild.tentLimit_signed_screen_moment j hInit hNonneg L hq (hRadius k)
      hζ' htilt hA hb hB (Real.rpow_nonneg hq.le (2 * ell)) ht hV hH hGc hG₀ hGb).2
    have hTransfer : (∫⁻ w, R w ∂Measure.map (fun ω => Z ω i) μ.completion) ≤
        ENNReal.ofReal (q^(2*ell) * Real.exp (-(∫ y, tent y * (V-H) (t,y))) *
          (∫ y, tent y * finitePointSourceKilledHeatKernel (V-H) 0 t x y)) := by
      rw [lintegral_map hRm hZi]
      have hEq : (fun ω => R (Z ω i)) =ᵐ[μ.completion] fun ω =>
          ENNReal.ofReal (q^(2*ell) * tentLimitField μ j ω t x *
            Real.exp (-(q * tentLimitField μ j ω t x -
              ∫ y, (tilt * G y) * tentLimitField μ j ω t y))) := by
        filter_upwards [hValues] with ω hω
        unfold R baseDensity
        simp_rw [show ∀ y, fieldValue (Z ω i) y = tentLimitField μ j ω t y from hω i,
          mul_assoc tilt, integral_const_mul]
        rw [mul_assoc, ← Real.exp_add]
        congr 3
        ring
      exact (lintegral_congr_ae hEq).trans_le (hSigned.trans_eq (by congr 1; ring))
    have hScreen := physical_reference_screen_lintegral L (Measure.map (fun ω => Z ω i) μ.completion)
      hq hell hC hb htilt.le hA hζ htB.1 htB.2 hEnv usePrefix k continuous_tent.measurable
      hTentI tent_nonneg hV hH hTransfer
    have hm : Measure.map (fun w : FieldGrid (tentGridSize N) => w i) Q =
        Measure.map (fun ω => Z ω i) μ.completion := by
      change Measure.map (fun w : FieldGrid (tentGridSize N) => w i)
        (Measure.map Z μ.completion) = _
      exact Measure.map_map hEval hZm
    rw [← hm] at hScreen
    have hObs : Measurable (fun w : WeightedProfile => ENNReal.ofReal (baseDensity q ell w x *
        Real.exp (tilt * if usePrefix then ∑ z ∈ Finset.range (k + 1),
          gaussianAverage b (dyadicRadius z) w x else gaussianAverage b (dyadicRadius k) w x))) := by
      apply Measurable.ennreal_ofReal
      apply ((continuous_baseDensity q ell).comp (continuous_id.prodMk (continuous_const (y := x)))).measurable.mul
      apply Measurable.exp
      apply Measurable.const_mul
      cases usePrefix
      · exact ((continuous_gaussianAverage hb (hRadius k)).comp
          (continuous_id.prodMk (continuous_const (y := x)))).measurable
      · exact Finset.measurable_fun_sum _ fun z _ => ((continuous_gaussianAverage hb (hRadius z)).comp
          (continuous_id.prodMk (continuous_const (y := x)))).measurable
    have hObsMap := lintegral_map (μ := Q) hObs hEval
    exact hObsMap.symm.trans_le hScreen
  refine ⟨fun i x _ => ?_, fun i k hk x _ => ?_⟩
  · simpa only [Bool.false_eq_true, if_false, Real.exp_zero, mul_one] using hOne false N le_rfl i x
  · simpa only [Bool.true_eq, if_true] using hOne true k hk i x

end SBM
