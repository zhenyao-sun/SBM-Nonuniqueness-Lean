import SBM.FrozenInitialConditioning

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

/-- Conditional cell responses add with their original probabilities.
Cells of measure zero contribute zero to the integrated response and
to the survival probability. -/
theorem finite_response_cell_sums
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsFiniteMeasure P]
    (cell : Ω → I) {G : Set Ω} (hG : MeasurableSet G)
    (hCell : ∀ i, MeasurableSet {ω | cell ω = i})
    (survive : I → Set Ω) (hSurvive : ∀ i, MeasurableSet (survive i))
    (v : I → Ω → ℝ) (hVi : ∀ i, Integrable (v i) P) {L B : ℝ} :
    let E (i : I) := G ∩ {ω | cell ω = i}
    let gate := {ω ∈ G | ω ∈ survive (cell ω)}
    (∀ i, P (E i) ≠ 0 → L ≤ ∫ ω in survive i, v i ω ∂P[|E i]) →
    (∀ i, P (E i) ≠ 0 → (P[|E i]).real (survive i) ≤ B) →
    L * P.real G ≤ ∫ ω in gate, v (cell ω) ω ∂P ∧ P.real gate ≤ B * P.real G := by
  intro E gate hLower hUpper
  let S (i : I) := E i ∩ survive i
  have hE (i : I) : MeasurableSet (E i) := hG.inter (hCell i)
  have hS (i : I) : MeasurableSet (S i) := (hE i).inter (hSurvive i)
  have hED : Pairwise (Disjoint on E) := fun i j hij => Set.disjoint_left.2 fun ω hi hj =>
    hij (hi.2.symm.trans hj.2)
  have hSD : Pairwise (Disjoint on S) := fun i j hij => (hED hij).mono inter_subset_left inter_subset_left
  have hGunion : G = ⋃ i, E i := by
    ext ω
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨cell ω,h,rfl⟩,fun ⟨_,h⟩ => h.1⟩
  have hGateUnion : gate = ⋃ i, S i := by
    ext ω
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨cell ω,⟨h.1,rfl⟩,h.2⟩,
      fun ⟨i,h⟩ => ⟨h.1.1,h.1.2.symm ▸ h.2⟩⟩
  have hMass : P.real G = ∑ i, P.real (E i) := by
    rw [hGunion,measureReal_iUnion_fintype hED hE]
  have hLift (i : I) : L * P.real (E i) ≤ ∫ ω in S i, v i ω ∂P ∧
      P.real (S i) ≤ B * P.real (E i) := by
    by_cases hi : P (E i) = 0
    · have hZero : P (S i) = 0 := measure_mono_null (inter_subset_left : S i ⊆ E i) hi
      simp only [measureReal_def,hi,hZero,ENNReal.toReal_zero,mul_zero,Measure.restrict_eq_zero.mpr hZero,integral_zero_measure,
        le_refl,and_self]
    · have hPos : 0 < P.real (E i) := ENNReal.toReal_pos hi (measure_ne_top _ _)
      have hEq : ∫ ω in survive i, v i ω ∂P[|E i] =
          (P.real (E i))⁻¹ * ∫ ω in S i, v i ω ∂P := by
        rw [ProbabilityTheory.cond,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,
          Measure.restrict_restrict (hSurvive i),inter_comm,ENNReal.toReal_inv,measureReal_def]
      have hM : (P[|E i]).real (survive i) = (P.real (E i))⁻¹ * P.real (S i) := by
        rw [measureReal_def,cond_apply' (hSurvive i),ENNReal.toReal_mul,ENNReal.toReal_inv]
        rfl
      have hLi := hLower i hi
      have hUi := hUpper i hi
      rw [hEq, ← div_eq_inv_mul] at hLi
      rw [hM, ← div_eq_inv_mul] at hUi
      exact ⟨(le_div_iff₀ hPos).1 hLi,(div_le_iff₀ hPos).1 hUi⟩
  have hSame (i : I) : (fun ω => v (cell ω) ω) =ᵐ[P.restrict (S i)] v i :=
    (ae_restrict_mem (hS i)).mono fun ω ho => by
      change v (cell ω) ω = v i ω
      rw [ho.1.2]
  have hVi' (i : I) : IntegrableOn (fun ω => v (cell ω) ω) (S i) P :=
    (hVi i).integrableOn.congr (hSame i).symm
  constructor
  · rw [hGateUnion,integral_iUnion_fintype hS hSD hVi',hMass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_congr_ae (hSame i)]
    exact (hLift i).1
  · rw [hGateUnion,measureReal_iUnion_fintype hSD hS,hMass,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hLift i).2

end SBM
