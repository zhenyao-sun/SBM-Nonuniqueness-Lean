import SBM.ConditionalExpectationMapLaw
import SBM.TemperedGridProfiles
import SBM.TemperedLimitPointMoments

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionFinitePointMild

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue fieldValue

theorem tentGridTime_pos (N : ℕ) (i : Fin (tentGridSize N)) : 0 < tentGridTime N i := by
  unfold tentGridTime gridTime
  have h : 0 ≤ dyadicRadius N := Real.rpow_nonneg (by norm_num) _
  positivity

theorem tentGridTime_strictMono (N : ℕ) : StrictMono (tentGridTime N) := by
  intro i j hij
  have h : 0 < dyadicRadius N := Real.rpow_pos_of_pos (by norm_num) _
  have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
  unfold tentGridTime gridTime
  exact add_lt_add_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hij' (by norm_num)) h) _

/-- The finite proposal grid law of the actual limit field. -/
noncomputable def temperedTentGridLaw (μ : Measure TemperedJointLawSpace)
    (N : ℕ) [MeasurableSpace (FieldGrid (tentGridSize N))] (j : Fin 2) :
    Measure (FieldGrid (tentGridSize N)) :=
  Measure.map (temperedTentGrid N j ∘ (id : TemperedLimitSample μ → TemperedJointLawSpace)) μ.completion

theorem measurable_temperedTentGrid_completed (μ : Measure TemperedJointLawSpace) (N : ℕ)
    [MeasurableSpace (FieldGrid (tentGridSize N))] [BorelSpace (FieldGrid (tentGridSize N))] (j : Fin 2) :
    Measurable (temperedTentGrid N j ∘ (id : TemperedLimitSample μ → TemperedJointLawSpace)) :=
  (continuous_temperedTentGrid N j).measurable.comp (measurePreserving_temperedLimitSample μ).measurable

theorem temperedTentGridLaw_eq_map (μ : Measure TemperedJointLawSpace) (N : ℕ)
    [MeasurableSpace (FieldGrid (tentGridSize N))] [BorelSpace (FieldGrid (tentGridSize N))] (j : Fin 2) :
    temperedTentGridLaw μ N j = Measure.map (temperedTentGrid N j) μ := by
  rw [temperedTentGridLaw, ← Measure.map_map (continuous_temperedTentGrid N j).measurable
    (measurePreserving_temperedLimitSample μ).measurable, (measurePreserving_temperedLimitSample μ).map_eq]

theorem ae_fieldValue_temperedTentGrid {μ : Measure TemperedJointLawSpace}
    (j : Fin 2) (N : ℕ)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x) :
    ∀ᵐ q : TemperedLimitSample μ ∂μ.completion, ∀ i x,
      fieldValue (temperedTentGrid N j q i) x = tentLimitField μ j q (tentGridTime N i) x := by
  filter_upwards [ae_tentLimitField_eq μ j hInit, hNonneg] with q he hn
  intro i x
  exact ((temperedJointField j q).fieldValue_profileAt _ (hn _ (tentGridTime_pos N i).le) x).trans
    (he _ (tentGridTime_pos N i).le x).symm

section Profile
variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]

theorem measurable_profilePairing {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun w : WeightedProfile => ∫ x, f x * fieldValue w x) := by
  have h (x : ℝ) : Measurable (fun w : WeightedProfile => fieldValue w x) :=
    (continuous_fieldValue.comp (continuous_id.prodMk (continuous_const (y := x)))).measurable
  have hc (w : WeightedProfile) : Continuous (fun x => fieldValue w x) :=
    continuous_fieldValue.comp ((continuous_const (y := w)).prodMk continuous_id)
  have hU : Measurable (fun p : ℝ × WeightedProfile => fieldValue p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable hc h
  have hm : Measurable (fun p : WeightedProfile × ℝ => f p.2 * fieldValue p.1 p.2) :=
    (hf.comp measurable_snd).mul
      (hU.comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end Profile

variable [mP : MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable {N : ℕ} [mGrid : MeasurableSpace (FieldGrid (tentGridSize N))]
  [BorelSpace (FieldGrid (tentGridSize N))]

set_option maxHeartbeats 700000 in
/-- The archived field-law requirements hold for the actual limit grid,
including the two-atom transform and the conditional one-pole transform. -/
theorem HasTentPointwiseMildEquations.tentGrid_fieldLaw
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x) :
    TentGridFieldLaw (temperedTentGridLaw μ N j) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let Ω := TemperedLimitSample μ
  let Z : Ω → FieldGrid (tentGridSize N) :=
    temperedTentGrid N j ∘ (id : Ω → TemperedJointLawSpace)
  let P := μ.completion
  let Q := Measure.map Z P
  have hZm : Measurable Z := measurable_temperedTentGrid_completed μ N j
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hZm.aemeasurable
  have hValues := ae_fieldValue_temperedTentGrid j N hInit hNonneg
  have hVal (i : Fin (tentGridSize N)) (x : ℝ) :
      Measurable (fun w : FieldGrid (tentGridSize N) => fieldValue (w i) x) := by
    have h : Continuous (fun w : FieldGrid (tentGridSize N) => (w i, x)) :=
      (continuous_apply i).prodMk continuous_const
    exact (continuous_fieldValue.comp h).measurable
  have hStrength : 0 < tentGridStrength N :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))
  change TentGridFieldLaw Q
  constructor
  · intro i x _
    apply (integrable_map_measure (hVal i x).aestronglyMeasurable hZm.aemeasurable).mpr
    refine (hMild.firstMoment j (tentGridTime_pos N i) x).1.congr ?_
    exact hValues.mono fun q hq => by
      change (temperedJointField j q).testedValue (tentGridTime N i) x =
        fieldValue (temperedTentGrid N j q i) x
      rw [hq i x, tentLimitField, if_pos (tentGridTime_pos N i)]
  · intro i x _ y
    obtain ⟨C, _, hM⟩ := hMild.exists_uniform_tentLimitField_moment j hNonneg
      (tentGridTime_pos N i).le 2 (by simp)
    have ht : tentGridTime N i ∈ Icc 0 (tentGridTime N i) := ⟨(tentGridTime_pos N i).le, le_rfl⟩
    have hI := (hM _ ht x).1.integrable_mul (hM _ ht y).1
    apply (integrable_map_measure ((hVal i x).mul (hVal i y)).aestronglyMeasurable hZm.aemeasurable).mpr
    exact hI.congr (hValues.mono fun q hq => by
      change tentLimitField μ j q _ x * tentLimitField μ j q _ y =
        fieldValue (temperedTentGrid N j q i) x * fieldValue (temperedTentGrid N j q i) y
      rw [hq i x, hq i y])
  · intro i x _ y a b ha hb V hV
    let m := Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false a) true b
    have hm (p : Bool) : 0 ≤ m p := by
      cases p <;> simp [m, Function.update, hStrength.le.trans ha, hb]
    let f (w : FieldGrid (tentGridSize N)) := Real.exp (-(a * fieldValue (w i) x + b * fieldValue (w i) y))
    have hf : Measurable f := (((hVal i x).const_mul a).add ((hVal i y).const_mul b)).neg.exp
    change (∫ w, f w ∂Q) = _
    rw [integral_map hZm.aemeasurable hf.aestronglyMeasurable]
    have h := hMild.tentLimit_laplace_atomic j hInit hNonneg hm hV (tentGridTime_pos N i)
    have hEq : (fun q => f (Z q)) =ᵐ[P] fun q => Real.exp (-(∑ k : Bool,
        m k * tentLimitField μ j q (tentGridTime N i) (if k then y else x))) := by
      filter_upwards [hValues] with q hq
      change Real.exp (-(a * fieldValue (temperedTentGrid N j q i) x +
        b * fieldValue (temperedTentGrid N j q i) y)) = _
      simp [m, hq i x, hq i y, add_comm]
    refine (integral_congr_ae hEq).trans (h.trans ?_)
    congr 2
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  · intro i k hki y _
    let R (w : FieldGrid (tentGridSize N)) := w k
    have hR : Measurable R := (continuous_apply k).measurable
    let H := mP.comap R
    refine ⟨H, hR.comap_le, measurable_iff_comap_le.mpr le_rfl, ?_⟩
    intro a ha V hV
    let s := tentGridTime N k
    let T := tentGridTime N i
    have hs : 0 ≤ s := (tentGridTime_pos N k).le
    have hsT : s < T := tentGridTime_strictMono N hki
    have hlag : T - s = gridLag (dyadicRadius N) (i.val - k.val) :=
      tentGridTime_sub_eq_lag hki.le
    let f (w : FieldGrid (tentGridSize N)) := Real.exp (-(a * fieldValue (w i) y))
    let g (w : FieldGrid (tentGridSize N)) :=
      Real.exp (-(∫ x, fieldValue (R w) x * V (T - s, x)))
    have hf : Measurable[mGrid] f := ((hVal i y).const_mul a).neg.exp
    have hgm : Measurable[H] g := by
      have hm := measurable_profilePairing (f := fun x => V (T - s, x))
        (hV.1.comp (measurable_const.prodMk measurable_id))
      have hm' : Measurable (fun w : WeightedProfile => Real.exp (-(∫ x, fieldValue w x * V (T - s, x)))) := by
        simpa only [mul_comm] using hm.neg.exp
      exact hm'.comp (measurable_iff_comap_le.mpr le_rfl : Measurable[H] R)
    have hfi : Integrable f Q :=
      (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (hStrength.le.trans ha) (fieldValue_nonneg _ _))
    have hgi : Integrable g Q :=
      (integrable_const (1 : ℝ)).mono'
        (hgm.mono hR.comap_le le_rfl).aestronglyMeasurable (ae_of_all _ fun w => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
          exact integral_nonneg fun x => mul_nonneg (fieldValue_nonneg _ _)
            (hV.2.1 _ (sub_pos.mpr hsT) x).1)
    have hPre : H.comap Z ≤ (temperedLimitBasis μ).filtration s := by
      rw [MeasurableSpace.comap_comp]
      exact (measurable_temperedLimit_profileAt μ j
        (proposalTimes (tentGridSize N) (m := dyadicRadius N) (Real.rpow_nonneg (by norm_num) _) k)).comap_le
    have he := hMild.tentLimit_conditionalLaplace_point j hInit hNonneg (hStrength.le.trans ha) hV hs hsT
    have hfa : f ∘ Z =ᵐ[P] fun q => Real.exp (-(a * tentLimitField μ j q T y)) :=
      hValues.mono fun q hq => by
        change Real.exp (-(a * fieldValue (temperedTentGrid N j q i) y)) = _
        rw [hq i y]
    have hga : (fun q => Real.exp (-(∫ x, V (T - s, x) * tentLimitField μ j q s x))) =ᵐ[P] g ∘ Z :=
      hValues.mono fun q hq => by
        change _ = Real.exp (-(∫ x, fieldValue (temperedTentGrid N j q k) x * V (T - s, x)))
        simp_rw [hq k, mul_comm]
        rfl
    have hMap := @condExp_map_of_tested_preimage Ω (FieldGrid (tentGridSize N))
      (inferInstanceAs (MeasurableSpace (TemperedLimitSample μ))) mGrid P
      (inferInstanceAs (IsFiniteMeasure μ.completion)) ((temperedLimitBasis μ).filtration s) H
      ((temperedLimitBasis μ).filtration.le s) hR.comap_le Z hZm hPre f g hfi hgi hgm
      ((condExp_congr_ae hfa).trans (he.trans hga))
    simpa only [g, R, hlag] using hMap

end SBM
