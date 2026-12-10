import SBM.FrozenInitialConditioning

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace SBM

/-- A common expectation bound on finite measurable selection cells
combines without any lower bound on the individual cell probabilities. -/
theorem integrable_cond_finite_cells {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) (hEP : P E ≠ 0)
    {Y : Ω → I} (hY : Measurable Y) (hFinite : (Set.range Y).Finite)
    {Z : Ω → ℝ} {C : ℝ}
    (hCells : ∀ i ∈ Set.range Y, P (E ∩ Y ⁻¹' {i}) ≠ 0 →
      Integrable Z P[|E ∩ Y ⁻¹' {i}] ∧ (∫ ω, Z ω ∂P[|E ∩ Y ⁻¹' {i}]) ≤ C) :
    Integrable Z P[|E] ∧ (∫ ω, Z ω ∂P[|E]) ≤ C := by
  classical
  let I₀ := hFinite.toFinset
  let cell (i : I) := E ∩ Y ⁻¹' {i}
  have hCell (i : I) : MeasurableSet (cell i) :=
    hE.inter (hY (measurableSet_singleton i))
  have hDis : Set.PairwiseDisjoint (↑I₀ : Set I) cell := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij ((show Y ω = i from hi.2).symm.trans (show Y ω = j from hj.2))
  have hCover : (⋃ i ∈ I₀, cell i) = E := by
    ext ω
    simp only [mem_iUnion, cell, mem_inter_iff, Set.mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨i, _, h, _⟩
      exact h
    · intro h
      exact ⟨Y ω, by simpa only [I₀, Set.Finite.mem_toFinset] using mem_range_self ω, h, rfl⟩
  have hInt (i : I) (hi : i ∈ I₀) :
      IntegrableOn Z (cell i) P ∧
        (∫ ω in cell i, Z ω ∂P) ≤ C * P.real (cell i) := by
    by_cases h : P (cell i) = 0
    · have hzero : P.restrict (cell i) = 0 := Measure.restrict_eq_zero.mpr h
      simp [IntegrableOn, hzero, measureReal_def, h]
    · obtain ⟨hI, hB⟩ := hCells i (by simpa only [I₀, Set.Finite.mem_toFinset] using hi) h
      have hp := ENNReal.toReal_pos h (measure_ne_top _ _)
      have hW : P (cell i) • P[|cell i] = P.restrict (cell i) := by
        change P (cell i) • ((P (cell i))⁻¹ • P.restrict (cell i)) = _
        rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]
      refine ⟨?_, ?_⟩
      · change Integrable Z (P.restrict (cell i))
        rw [← hW]
        exact hI.smul_measure (measure_ne_top _ _)
      rw [← hW, integral_smul_measure, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left hB hp.le).trans_eq (mul_comm _ _)
  have hOn : IntegrableOn Z E P := hCover ▸ integrableOn_finset_iUnion.2
    (fun i hi => (hInt i hi).1)
  have hBound : (∫ ω in E, Z ω ∂P) ≤ C * P.real E := by
    rw [← hCover, integral_biUnion_finset _ (fun i _ => hCell i) hDis (fun i hi => (hInt i hi).1),
      measureReal_biUnion_finset hDis (fun i _ => hCell i), mul_sum]
    exact sum_le_sum fun i hi => (hInt i hi).2
  have hp := ENNReal.toReal_pos hEP (measure_ne_top _ _)
  refine ⟨hOn.smul_measure (ENNReal.inv_ne_top.mpr hEP), ?_⟩
  change (∫ ω, Z ω ∂((P E)⁻¹ • P.restrict E)) ≤ C
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← div_eq_inv_mul]
  exact (div_le_iff₀ hp).2 hBound

end SBM

namespace SBM

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal

/-- Almost-sure statements local to every positive-mass cell hold
under the original selected law. -/
theorem ae_cond_finite_cells {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {Y : Ω → I} (hY : Measurable Y)
    (hFinite : (Set.range Y).Finite) {p : Ω → Prop}
    (hCells : ∀ i ∈ Set.range Y, P (E ∩ Y ⁻¹' {i}) ≠ 0 → ∀ᵐ ω ∂P[|E ∩ Y ⁻¹' {i}], p ω) :
    ∀ᵐ ω ∂P[|E], p ω := by
  classical
  let J := hFinite.toFinset
  let cell (i : J) := E ∩ Y ⁻¹' {i.val}
  let bad := {ω | ¬ p ω}
  have hNull (i : J) : P (bad ∩ cell i) = 0 := by
    have hm : MeasurableSet (cell i) := hE.inter (hY (measurableSet_singleton _))
    by_cases hi : P (cell i) = 0
    · exact measure_mono_null inter_subset_right hi
    · have hA := hCells i.val (hFinite.mem_toFinset.mp i.property) hi
      have hAC : P.restrict (cell i) ≪ P[|cell i] :=
        Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      have he : ∀ᵐ ω ∂P.restrict (cell i), p ω := hAC.ae_le hA
      rw [ae_iff, Measure.restrict_apply' hm] at he
      exact he
  have hCover : bad ∩ E ⊆ ⋃ i : J, bad ∩ cell i := by
    intro ω h
    let i : J := ⟨Y ω, hFinite.mem_toFinset.mpr (mem_range_self ω)⟩
    exact mem_iUnion.2 ⟨i, h.1,h.2,rfl⟩
  have hE' : ∀ᵐ ω ∂P.restrict E, p ω := by
    rw [ae_iff, Measure.restrict_apply' hE]
    exact measure_mono_null hCover (measure_iUnion_null hNull)
  exact Measure.smul_absolutelyContinuous.ae_le hE'

end SBM
