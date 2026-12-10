import SBM.RegularizedReplayMassWalsh
import SBM.FrozenWalshIncrement
import SBM.SelectionLatticeNegativePartBracket
import SBM.TiltedWalshCompensation

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace SBM

open SelectionLatticeCoordinate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The continuous actual gap mass after a freeze is its random starting
gap plus the difference of the two unweighted Walsh integrands restricted
to later times. Its centered square has the exact bracket compensator. -/
theorem RegularizedReplayState.exists_frozen_gap_walsh
    {η : ℝ} (hη : 0 ≤ η) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfI : Integrable f) (hgI : Integrable g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (V : RegularizedReplayState W η (BoundedPredictableField.freeHeat g hg hBg))
    {a T A : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (hSupportU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupportV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x)
    (hOrder : ∀ t ∈ Icc a T, ∀ ω x, V.field ω t x ≤ U.field ω t x) :
    let ℱ : Filtration (Icc a T) _ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    ∃ K : PredictableL2 F,
      K.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
        regularizedCoeff η (U.field p.1 p.2.1 p.2.2) - regularizedCoeff η (V.field p.1 p.2.1 p.2.2))) ∧
      ∃ M : ℝ → Ω → ℝ,
        (∀ ω, Continuous (fun t => M t ω)) ∧ (∀ t ω, 0 ≤ M t ω) ∧
        (∀ t ≥ a, Measurable[F.filtration t] (M t)) ∧
        (∀ t ∈ Icc a T, M t =ᵐ[P] fun ω => ((∫ x, U.field ω a x) - ∫ x, V.field ω a x) +
          W.walshProcess K t ω) ∧
        (∀ t ∈ Icc a T, M t =ᵐ[P] fun ω => ∫ x, U.field ω t x - V.field ω t x) ∧
        Martingale (fun t : Icc a T => fun ω => (M t ω - M a ω) ^ 2 - K.crossEnergy K t ω) ℱ P := by
  intro ℱ
  obtain ⟨J, hJ, X, hXc, hXm, hXw, hXf⟩ :=
    U.exists_continuous_mass_after_freeze hη hf hfI hBf ha haT hSupportU hPosU
  obtain ⟨L, hL, Y, hYc, hYm, hYw, hYf⟩ :=
    V.exists_continuous_mass_after_freeze hη hg hgI hBg ha haT hSupportV hPosV
  let K₀ := subtractWalshInputs J L
  let K := K₀.afterTime a
  have hK₀ : K₀.val = (timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (U.field p.1 p.2.1 p.2.2) - regularizedCoeff η (V.field p.1 p.2.1 p.2.2)) := by
    funext p
    change J.val p - L.val p = _
    rw [hJ, hL]
    by_cases hp : p ∈ timeCut Ω T <;> simp [hp]
  have hKVal : K.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (U.field p.1 p.2.1 p.2.2) - regularizedCoeff η (V.field p.1 p.2.1 p.2.2))) := by
    change (timeCut Ω a)ᶜ.indicator K₀.val = _
    rw [hK₀]
  let M (r : ℝ) (ω : Ω) := max 0 (X r ω - Y r ω)
  let I₀ (ω : Ω) := (∫ x, U.field ω a x) - ∫ x, V.field ω a x
  have hMc (ω : Ω) : Continuous (fun r => M r ω) := continuous_const.max ((hXc ω).sub (hYc ω))
  have hMm (r : ℝ) (hr : a ≤ r) : Measurable[F.filtration r] (M r) :=
    measurable_const.max ((hXm r hr).sub (hYm r hr))
  have hMass (r : ℝ) (hr : r ∈ Icc a T) :
      (fun ω => X r ω - Y r ω) =ᵐ[P] fun ω => ∫ x, U.field ω r x - V.field ω r x := by
    have hU := U.integrable_spatial_field hη hf hfI hBf (ha.trans_le hr.1) hSupportU
      (fun ω x => hPosU ω r x ⟨ha.trans_le hr.1, hr.2⟩)
    have hV := V.integrable_spatial_field hη hg hgI hBg (ha.trans_le hr.1) hSupportV
      (fun ω x => hPosV ω r x ⟨ha.trans_le hr.1, hr.2⟩)
    filter_upwards [hXf r hr, hYf r hr, hU.prod_right_ae, hV.prod_right_ae] with ω hX hY hi hj
    rw [hX, hY, integral_sub hi hj]
  have hRaw (r : ℝ) (hr : r ∈ Icc a T) : M r =ᵐ[P] fun ω => X r ω - Y r ω := by
    filter_upwards [hMass r hr] with ω hω
    change max 0 (X r ω - Y r ω) = _
    rw [hω, max_eq_right (integral_nonneg fun x => sub_nonneg.mpr (hOrder r hr ω x))]
  have hW (r : ℝ) (hr : r ∈ Icc a T) :
      M r =ᵐ[P] fun ω => I₀ ω + W.walshProcess K r ω := by
    filter_upwards [hRaw r hr, hXw r, hYw r, W.walshProcess_afterTime K₀ hr.1,
      walshProcess_subtractWalshInputs W J L r, walshProcess_subtractWalshInputs W J L a] with
      ω hRaw hX hY hCut hW hWa
    rw [hRaw, hX, hY, show W.walshProcess K r ω = _ from hCut,
      show W.walshProcess K₀ r ω = _ from hW, show W.walshProcess K₀ a ω = _ from hWa]
    unfold I₀
    ring
  have hAt : M a =ᵐ[P] I₀ := by
    filter_upwards [hW a ⟨le_rfl, haT⟩, W.walshProcess_afterTime K₀ (a := a) (t := a) le_rfl] with ω hM hK
    change W.walshProcess K a ω = W.walshProcess K₀ a ω - W.walshProcess K₀ a ω at hK
    rw [hM, hK, sub_self, add_zero]
  refine ⟨K, hKVal, M, hMc, fun _ _ => le_max_left _ _, hMm, hW,
    fun r hr => (hRaw r hr).trans (hMass r hr), ?_⟩
  let R (r : Icc a T) := W.crossCompensated K K r
  let lift (r : Icc a T) : ℝ≥0 := ⟨r, ha.le.trans r.property.1⟩
  have hR : Martingale R ℱ P :=
    ⟨fun t => (W.crossCompensated_martingale K K).1 (lift t),
      fun s t h => (W.crossCompensated_martingale K K).2 (lift s) (lift t) h⟩
  have hEq (r : Icc a T) :
      (fun ω => (M r ω - M a ω) ^ 2 - K.crossEnergy K r ω) =ᵐ[P] R r := by
    filter_upwards [hW r r.property, hAt] with ω hr ha'
    change (M r ω - M a ω) ^ 2 - K.crossEnergy K r ω = W.crossCompensated K K r ω
    rw [hr, ha', add_sub_cancel_left, WhiteNoise.crossCompensated, pow_two]
  have hAdapt (r : Icc a T) : StronglyMeasurable[ℱ r]
      (fun ω => (M r ω - M a ω) ^ 2 - K.crossEnergy K r ω) :=
    ((((hMm r r.property.1).sub ((hMm a le_rfl).mono (F.filtration.mono r.property.1) le_rfl)).pow_const
      2).sub (K.measurable_crossEnergy K r)).stronglyMeasurable
  exact ⟨hAdapt, fun s t hst =>
    (condExp_congr_ae (hEq t)).trans ((hR.condExp_ae_eq hst).trans (hEq s).symm)⟩

end SBM
