import SBM.DyadicScreenCenter
import SBM.FiniteSelectionCells

open MeasureTheory ProbabilityTheory Set Filter Finset
open SBM.SelectionInitialScreens SBM.SelectionPacking SBM.SelectionScreenInitialEnvelope

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

private theorem fieldDyadicPrefix_nonneg {n : ℕ} {α x : ℝ} {u : ℝ → ℝ}
    (hu : ∀ y, 0 ≤ u y) :
    0 ≤ prefixScreen n (fun j => fieldDyadicScreen α x j u) := by
  have hB (j : ℕ) : 0 ≤ fieldDyadicScreen α x j u :=
    integral_nonneg fun y => mul_nonneg
      (mul_nonneg (by unfold dyadicRadius; positivity) (Real.exp_pos _).le) (hu y)
  have h : fieldDyadicScreen α x 0 u ≤ prefixScreen n (fun j => fieldDyadicScreen α x j u) := by
    simpa only [prefixScreen, Nat.zero_add, sum_range_one, Nat.cast_zero, zero_add, div_one] using
      (Finset.le_sup' (f := fun k => (∑ j ∈ range (k + 1), fieldDyadicScreen α x j u) / ((k : ℝ) + 1))
        (show 0 ∈ range (n + 1) by simp))
  exact (hB 0).trans h

set_option maxHeartbeats 2300000 in
/-- The actual unforced Gaussian prefix estimate is uniform for
start-measurable random centers. Discretizing at one diffusive step
uses only the start sigma field and keeps the moment constant uniform. -/
theorem PrescribedRegularizedMildOn.selected_unforced_random_gaussian_prefix
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (n : ℕ) (htT : a + dyadicRadius n ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hb₀ : ∀ ω r x, r ∈ Ioc a (a + dyadicRadius n) → b ω r x = 0)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcmp : (2 * β) * (1 + 2 * α) ≤ α)
    (hC : 0 ≤ C) {X : Ω → ℝ} (hX : Measurable[F.filtration a] X)
    {R : ℝ} (hRX : ∀ ω, |X ω| ≤ R)
    (hu₀ : ∀ r ∈ Icc a (a + dyadicRadius n), ∀ᵐ ω ∂P[|E], ∀ y, 0 ≤ u ω r y)
    (hSpatial : ∀ r ∈ Icc a (a + dyadicRadius n), ∀ᵐ ω ∂P[|E], Integrable (u ω r))
    (hStart : ∀ᵐ ω ∂P[|E],
      prefixScreen n (fun j => fieldDyadicScreen β (X ω) j (u ω a)) ≤ C) :
    let t := a + dyadicRadius n
    let Y (ω : Ω) := prefixScreen n (fun j => fieldDyadicScreen (2 * α) (X ω) j (u ω t))
    let C' := Real.exp (2 * β) * C
    Integrable Y P[|E] ∧ (∫ ω, Y ω ∂P[|E]) ≤ Real.exp (2 * α) *
      (C' + Real.sqrt C' / (1 - (Real.sqrt 2)⁻¹)) := by
  intro t Y C'
  have hm : 0 < dyadicRadius n := Real.rpow_pos_of_pos (by norm_num) _
  have hat : a ≤ t := le_add_of_nonneg_right hm.le
  have hApprox := @bounded_center_finite_approximation Ω (F.filtration a) X hX R
    (Real.sqrt (dyadicRadius n)) (Real.sqrt_pos.mpr hm) hRX
  obtain ⟨Z, hZ, hFin, hDist⟩ := hApprox
  have hEm := F.filtration.le a _ hE
  have hZm : Measurable Z := hZ.mono (F.filtration.le a) le_rfl
  have hY : Measurable Y := measurable_fieldDyadicPrefix n (2 * α)
    (hX.mono (F.filtration.le a) le_rfl)
    ((U.predictable.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hEabs : P.restrict E ≪ P[|E] :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  apply integrable_cond_finite_cells hEm hEP hZm hFin
  intro z _ hPos
  let Cell := E ∩ Z ⁻¹' {z}
  let Q := P[|Cell]
  have hCell : MeasurableSet[F.filtration a] Cell := hE.inter (hZ (measurableSet_singleton _))
  have hQE : Q ≪ P[|E] := Measure.smul_absolutelyContinuous.trans
    ((Measure.restrict_mono inter_subset_left le_rfl).absolutelyContinuous.trans hEabs)
  have hC0 : 0 ≤ C' := mul_nonneg (Real.exp_pos _).le hC
  have hMem : ∀ᵐ ω ∂Q, ω ∈ Cell :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hCell))
  have hIncoming : ∀ᵐ ω ∂Q, ∀ k ≤ n,
      (∑ j ∈ range (k + 1), fieldDyadicScreen (2 * β) z j (u ω a)) ≤ C' * ((k : ℝ) + 1) := by
    filter_upwards [hMem, hQE.ae_le hStart, hQE.ae_le (hu₀ a ⟨le_rfl, hat⟩),
      hQE.ae_le (hSpatial a ⟨le_rfl, hat⟩)] with ω he hS hU hI
    have hz : Z ω = z := he.2
    have hD : |X ω - z| ≤ Real.sqrt (dyadicRadius n) := hz ▸ hDist ω
    have h := fieldDyadicPrefix_move_center_le hβ.le hD hI hU hS
    exact (prefixScreen_le_iff _ _ _).1 h
  obtain ⟨hI, hExpected⟩ := U.selected_unforced_gaussian_prefix hη ha n htT
    hf hfI hb hbI hb₀ hCell hPos hα (mul_pos (by norm_num) hβ) hcmp hC0 z
    (fun r hr => hQE.ae_le (hu₀ r hr)) hIncoming
  let Y' (ω : Ω) := prefixScreen n (fun j => fieldDyadicScreen α z j (u ω t))
  have hDom : ∀ᵐ ω ∂Q, 0 ≤ Y ω ∧ Y ω ≤ Real.exp (2 * α) * Y' ω := by
    filter_upwards [hMem, hQE.ae_le (hu₀ t ⟨hat, le_rfl⟩),
      hQE.ae_le (hSpatial t ⟨hat, le_rfl⟩)] with ω he hU hI
    have hz : Z ω = z := he.2
    have hd : |z - X ω| ≤ Real.sqrt (dyadicRadius n) := by
      rw [abs_sub_comm, ← hz]
      exact hDist ω
    exact ⟨fieldDyadicPrefix_nonneg hU,
      fieldDyadicPrefix_move_center_le hα.le hd hI hU (le_refl (Y' ω))⟩
  have hYi : Integrable Y Q := (hI.const_mul _).mono' hY.aestronglyMeasurable
    (hDom.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  refine ⟨hYi, (integral_mono_ae hYi (hI.const_mul _) (hDom.mono fun _ h => h.2)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hExpected (Real.exp_pos _).le

end SBM
