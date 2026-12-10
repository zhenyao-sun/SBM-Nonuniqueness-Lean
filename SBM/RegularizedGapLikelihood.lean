import SBM.RegularizedReplayMass
import SBM.SelectionLikelihoodLowerTail

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F} {η : ℝ}

/-- The normalized nonnegative mass of an ordered pair. Clamping supplies
a nonnegative representative even on exceptional samples at which one
of the spatial integrals is undefined. -/
noncomputable def regularizedGapLikelihood (u v : Field Ω) (z : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  if 0 < t then (max 0 ((∫ x, u ω t x) - ∫ x, v ω t x)) / z else 1

/-- Once comparison provides an ordered nonnegative pair, its normalized
mass defines an actual terminal likelihood of mean one. -/
theorem RegularizedReplayState.gap_likelihood_martingale
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (V : RegularizedReplayState W η (BoundedPredictableField.freeHeat g hg hBg))
    (hU : U.control = fun _ _ _ => 0) (hV : V.control = fun _ _ _ => 0)
    (hfi : Integrable f) (hgi : Integrable g) (hη : 0 ≤ η)
    (hV₀ : ∀ ω t x, 0 ≤ V.field ω t x)
    (hOrder : ∀ ω t x, V.field ω t x ≤ U.field ω t x)
    {z : ℝ} (hz : 0 < z) (hzEq : z = (∫ x, f x) - ∫ x, g x) :
    let D := regularizedGapLikelihood U.field V.field z
    Martingale D F.filtration P ∧ (∀ t ω, 0 ≤ D t ω) ∧
      (∀ t ≥ 0, (∫ ω, D t ω ∂P) = 1) ∧
      ∀ t > 0, D t =ᵐ[P] fun ω => (∫ x, U.field ω t x - V.field ω t x) / z := by
  let D := regularizedGapLikelihood U.field V.field z
  let M (t : ℝ) (ω : Ω) := if 0 < t then ∫ x, U.field ω t x else ∫ x, f x
  let N (t : ℝ) (ω : Ω) := if 0 < t then ∫ x, V.field ω t x else ∫ x, g x
  let L := z⁻¹ • (M - N)
  have hU₀ (ω : Ω) (t x : ℝ) : 0 ≤ U.field ω t x := (hV₀ ω t x).trans (hOrder ω t x)
  have hM : Martingale M F.filtration P := U.unforced_mass_martingale hf hBf hU hfi hη hU₀
  have hN : Martingale N F.filtration P := V.unforced_mass_martingale hg hBg hV hgi hη hV₀
  have hL : Martingale L F.filtration P := by
    simpa only [L, sub_eq_add_neg] using (hM.add hN.neg).smul z⁻¹
  have hSec (t : ℝ) (ht : 0 < t) :
      ∀ᵐ ω ∂P, Integrable (U.field ω t) ∧ Integrable (V.field ω t) :=
    ((U.integrable_unforced_spatial_field hf hBf hU hfi ht (fun ω x => hU₀ ω t x)).prod_right_ae).and
      ((V.integrable_unforced_spatial_field hg hBg hV hgi ht (fun ω x => hV₀ ω t x)).prod_right_ae)
  have hGap (t : ℝ) (ht : 0 < t) :
      D t =ᵐ[P] fun ω => (∫ x, U.field ω t x - V.field ω t x) / z := by
    filter_upwards [hSec t ht] with ω hω
    simp only [D, regularizedGapLikelihood, if_pos ht, integral_sub hω.1 hω.2,
      max_eq_right (sub_nonneg.mpr (integral_mono hω.2 hω.1 (hOrder ω t)))]
  have hEq (t : ℝ) : D t =ᵐ[P] L t := by
    by_cases ht : 0 < t
    · filter_upwards [hGap t ht, hSec t ht] with ω he hω
      simpa only [L, M, N, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, if_pos ht,
        integral_sub hω.1 hω.2, div_eq_inv_mul] using he
    · exact ae_of_all _ fun ω => by
        simp only [D, regularizedGapLikelihood, L, M, N, if_neg ht,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hzEq, inv_mul_cancel₀ hz.ne']
  have hAdapt (t : ℝ) : StronglyMeasurable[F.filtration t] (D t) := by
    by_cases ht : 0 < t
    · have hDiff := (hM.1 t).sub (hN.1 t)
      have he : D t = fun ω => max 0 ((M - N) t ω) / z := by
        funext ω
        simp [D, regularizedGapLikelihood, M, N, ht]
      rw [he]
      exact ((measurable_const.max hDiff.measurable).div_const z).stronglyMeasurable
    · have he : D t = fun _ => 1 := funext fun _ => if_neg ht
      rw [he]
      exact stronglyMeasurable_const
  have hD : Martingale D F.filtration P := by
    refine ⟨hAdapt, fun s t hst => ?_⟩
    exact (condExp_congr_ae (hEq t)).trans ((hL.condExp_ae_eq hst).trans (hEq s).symm)
  refine ⟨hD, ?_, ?_, hGap⟩
  · intro t ω
    by_cases ht : 0 < t
    · rw [regularizedGapLikelihood, if_pos ht]
      exact div_nonneg (le_max_left _ _) hz.le
    · simp [regularizedGapLikelihood, ht]
  · intro t ht
    rw [← integral_condExp (F.filtration.le 0), integral_congr_ae (hD.condExp_ae_eq ht)]
    simp [D, regularizedGapLikelihood, measureReal_univ_eq_one]

end SBM
