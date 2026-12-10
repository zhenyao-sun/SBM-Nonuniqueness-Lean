import SBM.RandomSourceBrownian
import SBM.FrozenInitialConditioning
import SBM.FiniteVectorIndependence

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An observation independent of a past sigma field keeps its law
and its independence from that field after selecting a past event. -/
theorem hasLaw_indep_cond_event_of_indep {S : Type} [mS : MeasurableSpace S]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet[m] E) (hEP : P E ≠ 0)
    {X : Ω → S} (hX : @Measurable Ω S mΩ mS X) {ν : Measure S}
    (hLaw : HasLaw X ν P) (hInd : Indep (mS.comap X) m P) :
    HasLaw X ν P[|E] ∧ Indep (mS.comap X) m P[|E] := by
  let Q := P[|E]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hEm := hm _ hE
  have hComap : mS.comap X ≤ mΩ := hX.comap_le
  have hEq {A : Set Ω} (hA : MeasurableSet[mS.comap X] A) : Q A = P A := by
    change P[A|E] = P A
    rw [cond_apply hEm, inter_comm,
      (hInd.indepSet_of_measurableSet hA hE).measure_inter_eq_mul]
    rw [mul_left_comm, ENNReal.inv_mul_cancel hEP (measure_ne_top _ _), mul_one]
  refine ⟨⟨hX.aemeasurable, ?_⟩, ?_⟩
  · rw [← hLaw.map_eq]
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hX hA, Measure.map_apply hX hA]
    exact hEq ⟨A, hA, rfl⟩
  · apply (indep_iff_forall_indepSet Q).2
    intro A B hA hB
    apply (indepSet_iff_measure_inter_eq_mul (hComap _ hA) (hm _ hB) Q).2
    change P[A ∩ B|E] = Q A * P[B|E]
    rw [hEq hA, cond_apply hEm, cond_apply hEm]
    rw [show E ∩ (A ∩ B) = A ∩ (E ∩ B) by ac_rfl,
      (hInd.indepSet_of_measurableSet hA (hE.inter hB)).measure_inter_eq_mul]
    ac_rfl

variable {F : StochasticBasis Ω P}


/-- A specified version of the actual random-center Walsh coordinate,
including the one used to define the reference stop, keeps its Gaussian
increment laws under an earlier measurable selection. -/
theorem WhiteNoise.selected_bumpBrownian_law (W : WhiteNoise F)
    {a T m R : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (hm : 0 < m) (hR : 0 ≤ R)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {X : Ω → ℝ} (hX : Measurable[F.filtration a] X)
    {w : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L w)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (B : ℝ → Ω → ℝ)
    (hB : ∀ t, B t =ᵐ[P] W.walshProcess
      (PredictableL2.ofStartMeasurableBump ha haT hm hX hL.continuous.measurable hunit) t) :
    let Q := P[|E]
    B a =ᵐ[Q] 0 ∧
      ∀ s ∈ Icc a T, ∀ t ∈ Icc a T, s ≤ t →
      HasLaw (B t - B s) (gaussianReal 0 (t - s).toNNReal) Q ∧
      Indep ((borel ℝ).comap (B t - B s)) (F.filtration s) Q := by
  intro Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  obtain ⟨C, hCm, _, hC₀, hCe, hC⟩ :=
    W.exists_startMeasurable_bumpBrownian ha haT hm hR hX hL hw₀ hunit
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hBC (t : ℝ) : B t =ᵐ[Q] C t := hQ.ae_le ((hB t).trans (hCe t).symm)
  refine ⟨(hBC a).trans (hQ.ae_le hC₀), ?_⟩
  intro s hs t ht hst
  obtain ⟨_, hLaw, hInd⟩ := hC s hs t ht hst
  obtain ⟨hLawQ, hIndQ⟩ := hasLaw_indep_cond_event_of_indep (F.filtration.le s)
    (F.filtration.mono hs.1 _ hE) hEP
    (((hCm t (ha.trans ht.1)).mono (F.filtration.le t) le_rfl).sub
      ((hCm s (ha.trans hs.1)).mono (F.filtration.le s) le_rfl)) hLaw hInd
  have he : (C t - C s) =ᵐ[Q] B t - B s := (hBC t).symm.sub (hBC s).symm
  exact ⟨hLawQ.congr he.symm, indep_comap_congr_ae hIndQ he.symm⟩

end SBM
