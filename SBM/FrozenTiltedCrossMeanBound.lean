import SBM.FrozenTiltedTestExpectation
import SBM.WalshSpatialEnvelope
import SBM.RegularizedGapTiltedMass

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 2600000 in
/-- For an actual ordered frozen pair, a bounded nonnegative test of
the lower field gains at most half the elapsed time under the gap
likelihood. The mixed coefficient bound controls the expected cross
energy before any localization. -/
theorem frozen_tilted_mixedCrossMean_le
    {η a r T : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (har : a ≤ r) (hrT : r ≤ T)
    (u v : Field Ω) (k g : PredictableL2 F) (ψ : ℝ → ℝ → ℝ)
    (hψ : ∀ q ∈ Ioc a r, ∀ x, 0 ≤ ψ q x ∧ ψ q x ≤ 1)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (u p.1 p.2.1 p.2.2) - regularizedCoeff η (v p.1 p.2.1 p.2.2))))
    (hg : g.val = fun p => (if a ≤ p.2.1 ∧ p.2.1 < r then ψ p.2.1 p.2.2 else 0) *
      regularizedCoeff η (v p.1 p.2.1 p.2.2))
    (hOrder : ∀ q ∈ Ioc a r, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω q x ∧ v ω q x ≤ u ω q x)
    (hSpatial : ∀ q ∈ Ioc a r, ∀ᵐ ω ∂P, Integrable (fun x => u ω q x - v ω q x))
    {d : Ω → ℝ} (hd : Measurable d) {B : ℝ} (hdB : ∀ ω, ‖d ω‖ ≤ B)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E)
    (hd₀ : ∀ ω ∈ E, 0 ≤ d ω)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hDa : D a =ᵐ[P] fun _ => 1)
    (hDgap : ∀ q ∈ Ioc a r, ∀ᵐ ω ∂P, ω ∈ E → D q ω = d ω * ∫ x, u ω q x - v ω q x) :
    (∫ ω in E, d ω * k.crossEnergy g r ω ∂P) ≤ (r - a) * (P.real E / 2) := by
  let νTime := volume.restrict (Ioc a r)
  let γ (ω : Ω) (q : ℝ) := d ω * k.crossRate g ω q
  have hEi : MeasurableSet E := F.filtration.le a E hE
  have hCut₀ : k.crossEnergy g a = 0 := by
    funext ω
    unfold PredictableL2.crossEnergy
    have hz (z : SpaceTime) : (k.restrictTime a).val (ω, z) = 0 := by
      change (timeCut Ω a).indicator k.val (ω, z) = _
      rw [hk]
      by_cases he : (ω, z) ∈ timeCut Ω a <;> simp [he]
    simp [hz]
  have hγi : Integrable (uncurry γ) ((P.restrict E).prod νTime) := by
    have hi := (k.integrable_crossRate g (s := a) (t := r) ha).bdd_mul
      ((hd.comp measurable_fst).aestronglyMeasurable) ⟨B, fun p => hdB p.1⟩
    refine hi.mono_measure (Measure.le_iff.mpr fun S hS => ?_)
    rw [Measure.prod_apply hS, Measure.prod_apply hS]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hIn (q : ℝ) (hq : q ∈ Ioc a r) : ∀ᵐ ω ∂P.restrict E, 0 ≤ γ ω q ∧ γ ω q ≤ D q ω / 2 := by
    filter_upwards [ae_restrict_of_ae (hOrder q hq), ae_restrict_of_ae (hSpatial q hq),
      ae_restrict_of_ae (hDgap q hq), ae_restrict_mem hEi] with ω ho hgi hdq he
    have hP (x : ℝ) : regularizedCoeff η (v ω q x) *
        (regularizedCoeff η (u ω q x) - regularizedCoeff η (v ω q x)) ≤ (u ω q x - v ω q x) / 2 :=
      regularizedCoeff_mixed_le hη (ho x).1 (ho x).2
    have hNN (x : ℝ) : 0 ≤ regularizedCoeff η (u ω q x) - regularizedCoeff η (v ω q x) :=
      sub_nonneg.mpr (by
        unfold regularizedCoeff
        exact sub_le_sub_right (Real.sqrt_le_sqrt
          (add_le_add_right (max_le_max (ho x).2 le_rfl) η)) _ )
    have hCoeff (x : ℝ) : 0 ≤ regularizedCoeff η (v ω q x) :=
      regularizedCoeff_nonneg η _
    have hPt (x : ℝ) : 0 ≤ k.val (ω, q, x) * g.val (ω, q, x) ∧
        k.val (ω, q, x) * g.val (ω, q, x) ≤ (u ω q x - v ω q x) / 2 := by
      have hqa : (ω, q, x) ∉ timeCut Ω a := fun h => hq.1.not_ge h.2.1.2
      have hqt : (ω, q, x) ∈ timeCut Ω T :=
        ⟨mem_univ _, ⟨ha.trans_lt hq.1, hq.2.trans hrT⟩, mem_univ _⟩
      rw [hk, hg, indicator_of_mem (mem_compl hqa), indicator_of_mem hqt]
      dsimp only
      by_cases hqr : q < r
      · rw [if_pos ⟨hq.1.le, hqr⟩]
        refine ⟨mul_nonneg (hNN x) (mul_nonneg (hψ q hq x).1 (hCoeff x)), ?_⟩
        calc
          _ = ψ q x * (regularizedCoeff η (v ω q x) * (regularizedCoeff η (u ω q x) -
              regularizedCoeff η (v ω q x))) := by ring
          _ ≤ _ := (mul_le_of_le_one_left (mul_nonneg (hCoeff x) (hNN x)) (hψ q hq x).2).trans (hP x)
      · simp only [if_neg (fun h : a ≤ q ∧ q < r => hqr h.2), zero_mul, mul_zero]
        exact ⟨le_rfl, div_nonneg (sub_nonneg.mpr (ho x).2) (by norm_num)⟩
    have hi : k.crossRate g ω q ≤ (∫ x, u ω q x - v ω q x) / 2 := by
      unfold PredictableL2.crossRate
      rw [← integral_div]
      exact integral_mono_of_nonneg (ae_of_all _ fun x => (hPt x).1) (hgi.div_const 2)
        (ae_of_all _ fun x => (hPt x).2)
    refine ⟨mul_nonneg (hd₀ ω he) (integral_nonneg fun x => (hPt x).1), ?_⟩
    change d ω * k.crossRate g ω q ≤ _
    rw [hdq he, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hi (hd₀ ω he)
  have hMean (q : ℝ) (hq : q ∈ Ioc a r) : (∫ ω in E, γ ω q ∂P) ≤ P.real E / 2 := by
    have he := hD.setIntegral_eq hq.1.le (s := E) hE
    have hP : (∫ ω in E, D q ω ∂P) = P.real E := by
      rw [← he, integral_congr_ae (ae_restrict_of_ae hDa), setIntegral_const, smul_eq_mul, mul_one]
    have hqi : Integrable (fun ω => D q ω / 2) (P.restrict E) := ((hD.integrable q).div_const 2).integrableOn
    refine (integral_mono_of_nonneg ((hIn q hq).mono fun _ he => he.1) hqi
      ((hIn q hq).mono fun _ he => he.2)).trans_eq ?_
    rw [integral_div, hP]
  have hEq : (fun ω => d ω * k.crossEnergy g r ω) =ᵐ[P.restrict E]
      fun ω => ∫ q, γ ω q ∂νTime := by
    filter_upwards [ae_restrict_of_ae (k.crossEnergy_sub_ae_eq_intervalIntegral g ha har)] with ω he
    have hh : k.crossEnergy g r ω = ∫ q in a..r, k.crossRate g ω q := by
      simpa only [hCut₀, Pi.zero_apply, sub_zero] using he
    rw [hh, intervalIntegral.integral_of_le har, ← integral_const_mul]
  calc
    _ = ∫ ω in E, (∫ q, γ ω q ∂νTime) ∂P := integral_congr_ae hEq
    _ = ∫ p, uncurry γ p ∂(P.restrict E).prod νTime := (integral_prod _ hγi).symm
    _ = ∫ q, (∫ ω in E, γ ω q ∂P) ∂νTime := integral_prod_symm _ hγi
    _ ≤ _ := by
      refine (integral_mono_ae hγi.integral_prod_right (integrable_const _)
        ((ae_restrict_mem measurableSet_Ioc).mono fun q hq => hMean q hq)).trans_eq ?_
      rw [integral_const, smul_eq_mul]
      congr 1
      simp [νTime, measureReal_def, Real.volume_Ioc, sub_nonneg.mpr har]

end SBM
