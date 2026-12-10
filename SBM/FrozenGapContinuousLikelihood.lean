import SBM.FrozenGapTestCompensation
import SBM.PredictableContinuousControl

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The continuous gap produces a predictable density on its active
time interval. It agrees there with one plus the original gap Walsh
increment times the bounded inverse starting mass. -/
theorem WhiteNoise.exists_frozen_gap_density (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (k : PredictableL2 F)
    {M : ℝ → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM₀ : ∀ t ω, 0 ≤ M t ω)
    (hMm : ∀ t ≥ a, Measurable[F.filtration t] (M t))
    (hMw : ∀ t ∈ Icc a T, M t =ᵐ[P] fun ω => M a ω + W.walshProcess k t ω)
    {A : Set Ω} (hA : MeasurableSet[F.filtration a] A)
    {δ : ℝ} (hδ : 0 < δ) (hStart : ∀ ω ∈ A, δ ≤ M a ω) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun t => F.filtration t, fun _ _ h => F.filtration.mono h,
      fun t => F.filtration.le t⟩
    let c := A.indicator (fun ω => (M a ω)⁻¹)
    ∃ D : ℝ → Ω → ℝ,
      (∀ t ω, 0 ≤ D t ω) ∧
      (∀ t ≤ a, ∀ ω, D t ω = 1) ∧
      (∀ ω, ContinuousOn (fun t => D t ω) (Icc a T)) ∧
      (∀ t ∈ Icc a T, ∀ ω ∈ A, D t ω = M t ω / M a ω) ∧
      (∀ t ∈ Icc a T, D t =ᵐ[P] fun ω => 1 + c ω * W.walshProcess k t ω) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.2.1 z.1) ∧
      Martingale (fun t : Icc a T => D t) ℱ P ∧
      (∀ t ∈ Icc a T, (∫ ω, D t ω ∂P) = 1) := by
  intro ℱ c
  let R (t : ℝ) (ω : Ω) := if ω ∈ A then M t ω / M a ω else 1
  let D (t : ℝ) (ω : Ω) := if t ∈ Ioc a T then R t ω else 1
  have hR₀ (t : ℝ) (ω : Ω) : 0 ≤ R t ω := by
    unfold R
    split
    · exact div_nonneg (hM₀ _ _) (hM₀ _ _)
    · exact zero_le_one
  have hRa (ω : Ω) : R a ω = 1 := by
    unfold R
    split
    · exact div_self (hδ.trans_le (hStart _ ‹ω ∈ A›)).ne'
    · rfl
  have hEq (t : ℝ) (ht : t ∈ Icc a T) (ω : Ω) : D t ω = R t ω := by
    rcases lt_or_eq_of_le ht.1 with h | rfl
    · exact if_pos ⟨h, ht.2⟩
    · simp [D, hRa]
  have hRm (t : ℝ) (ht : a ≤ t) : Measurable[F.filtration t] (R t) := by
    have hA' := F.filtration.mono ht _ hA
    have hNow := hMm t ht
    have hInitial := (hMm a le_rfl).mono (F.filtration.mono ht) le_rfl
    letI : MeasurableSpace Ω := F.filtration t
    exact Measurable.ite hA' (hNow.div hInitial) measurable_const
  have hRc (ω : Ω) : Continuous (fun t => R t ω) := by
    by_cases hω : ω ∈ A
    · simpa only [R, if_pos hω] using (hMc ω).div_const (M a ω)
    · simp [R, hω, continuous_const]
  have hPred := F.predictable_continuousControl ha (T := T) (fun t ω => R t ω - 1) (fun _ => 1)
    (fun t ht => (hRm t ht.1).sub_const _) (fun ω => ((hRc ω).sub continuous_const).continuousOn)
    measurable_const
  have hDpred : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.2.1 z.1) := by
    convert hPred.add_const 1 using 1
    funext z
    by_cases hz : z.2.1 ∈ Ioc a T
    · simp only [D, if_pos hz, mul_one]
      ring
    · simp only [D, if_neg hz, zero_add]
  have hC (ω : Ω) : ‖c ω‖ ≤ δ⁻¹ := by
    by_cases hω : ω ∈ A
    · have hp : 0 < M a ω := hδ.trans_le (hStart ω hω)
      simp only [c, indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
      exact (inv_le_inv₀ hp hδ).2 (hStart ω hω)
    · simp [c, hω, hδ.le]
  have hc : StronglyMeasurable[F.filtration a] c := ((hMm a le_rfl).inv.indicator hA).stronglyMeasurable
  have hNoise (t : ℝ) (ht : t ∈ Icc a T) :
      D t =ᵐ[P] fun ω => 1 + c ω * W.walshProcess k t ω := by
    filter_upwards [hMw t ht] with ω he
    rw [hEq t ht]
    by_cases hω : ω ∈ A
    · have hne := (hδ.trans_le (hStart ω hω)).ne'
      rw [show R t ω = M t ω / M a ω from if_pos hω, he, add_div, div_self hne]
      simp [c, hω, div_eq_inv_mul]
    · simp [R, c, hω]
  have hN : Martingale (fun t : Icc a T => fun ω => c ω * W.walshProcess k t ω) ℱ P := by
    have hWm := W.walshProcess_martingale k
    refine ⟨fun t => (hc.mono (F.filtration.mono t.property.1)).mul (hWm.1 t), fun s t hst => ?_⟩
    have hi : Integrable (c * W.walshProcess k t) P := (hWm.integrable t).bdd_mul
      (hc.mono (F.filtration.le a)).aestronglyMeasurable ⟨δ⁻¹, hC⟩
    refine (condExp_mul_of_stronglyMeasurable_left (hc.mono (F.filtration.mono s.property.1))
      hi (hWm.integrable t)).trans ?_
    filter_upwards [hWm.condExp_ae_eq (show (s : ℝ) ≤ t from hst)] with ω hω
    exact congrArg (c ω * ·) hω
  have hRef := (martingale_const ℱ P (1 : ℝ)).add hN
  have hDmart : Martingale (fun t : Icc a T => D t) ℱ P := by
    refine ⟨fun t => ?_, fun s t hst => ?_⟩
    · change StronglyMeasurable[F.filtration t] (D t)
      have he : D t = R t := funext (hEq t t.property)
      rw [he]
      exact (hRm t t.property.1).stronglyMeasurable
    · exact (condExp_congr_ae (hNoise t t.property)).trans
        ((hRef.condExp_ae_eq hst).trans (hNoise s s.property).symm)
  have hBefore (t : ℝ) (ht : t ≤ a) (ω : Ω) : D t ω = 1 :=
    if_neg (fun h => ht.not_gt h.1)
  have hCont (ω : Ω) : ContinuousOn (fun t => D t ω) (Icc a T) :=
    (hRc ω).continuousOn.congr fun t ht => hEq t ht ω
  refine ⟨D, ?_, hBefore, hCont, ?_, hNoise, hDpred, hDmart, ?_⟩
  · intro t ω
    unfold D
    split
    · exact hR₀ _ _
    · exact zero_le_one
  · intro t ht ω hω
    rw [hEq t ht]
    exact if_pos hω
  · intro t ht
    have hOne : D a = fun _ => 1 := by funext ω; simp [D]
    have h := hDmart.condExp_ae_eq (i := ⟨a, le_rfl, haT⟩) (j := ⟨t, ht⟩) ht.1
    change P[D t | F.filtration a] =ᵐ[P] D a at h
    rw [← integral_condExp (F.filtration.le a), integral_congr_ae h, hOne]
    simp

end SBM
