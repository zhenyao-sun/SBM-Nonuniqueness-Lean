import SBM.SelectionPairExpectation
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set

namespace SBM.SelectionPacking

/-- The spatial strip for a close pair of proposals supported on the
archived spatial window. -/
def proposalStrip (r : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (-1 : ℝ) 1 ∧ z.2 ∈ Icc (-1 : ℝ) 1 ∩ Icc (z.1 - r) (z.1 + r)}

theorem proposalStrip_measurable (r : ℝ) : MeasurableSet (proposalStrip r) := by
  change MeasurableSet
    (Prod.fst ⁻¹' Icc (-1 : ℝ) 1 ∩ (Prod.snd ⁻¹' Icc (-1 : ℝ) 1 ∩
      ({z : ℝ × ℝ | z.1 - r ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ z.1 + r})))
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_Icc.preimage measurable_snd).inter
      ((measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const))))

/-- Once the time lag fits in the radius, being close is exactly lying in
the spatial strip on the event that both proposals occur. -/
theorem closePairEvent_eq_strip {Ω : Type*} (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    {m r : ℝ} (hm : 0 ≤ m) {i j : ℕ} (hij : j < i)
    (htime : Real.sqrt (gridLag m (i - j)) ≤ r)
    (hsupport : ∀ a ω, ω ∈ A a → x a ω ∈ Icc (-1 : ℝ) 1) :
    closePairEvent A x m r i j =
      (A i ∩ A j) ∩ {ω | (x i ω, x j ω) ∈ proposalStrip r} := by
  ext ω
  simp only [closePairEvent, mem_inter_iff, mem_setOf_eq, gridDistance_of_earlier hm _ hij.le,
    max_le_iff, htime, true_and, proposalStrip]
  constructor
  · rintro ⟨⟨hi, hj⟩, h⟩
    have h' := abs_le.mp h
    exact ⟨⟨hi, hj⟩, hsupport i ω hi, hsupport j ω hj, ⟨by linarith [h'.2], by linarith [h'.1]⟩⟩
  · rintro ⟨⟨hi, hj⟩, _, _, h⟩
    exact ⟨⟨hi, hj⟩, abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩⟩

private theorem integral_strip_eq_iterated (r : ℝ) (f : ℝ × ℝ → ℝ)
    (hf : Integrable ((proposalStrip r).indicator f) ((volume : Measure ℝ).prod volume)) :
    (∫ z, (proposalStrip r).indicator f z ∂(volume : Measure ℝ).prod volume) =
      ∫ v in Icc (-1 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1 ∩ Icc (v - r) (v + r), f (v, w) := by
  rw [integral_prod _ hf, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  classical
  by_cases h : v ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem h, ← integral_indicator (measurableSet_Icc.inter measurableSet_Icc)]
    have h' : -1 ≤ v ∧ v ≤ 1 := h
    exact integral_congr_ae (ae_of_all _ fun w => by simp [proposalStrip, indicator_apply, h'])
  · rw [indicator_of_notMem h]
    have h' : ¬(-1 ≤ v ∧ v ≤ 1) := h
    simp [proposalStrip, h']

/-- For a conditional joint strip law expressed by the product of two proposal
densities, bound its probability by the spatial integral of the expected
product of the two unscreened densities. This moves the field expectation
inside the spatial integral, where the archived two-time estimate applies. -/
theorem pair_strip_law_le_of_dominated_densities {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] (r p : ℝ)
    (u v L M : Ω → ℝ → ℝ)
    (hu : ∀ ω t, 0 ≤ u ω t ∧ u ω t ≤ L ω t)
    (hv : ∀ ω t, 0 ≤ v ω t ∧ v ω t ≤ M ω t)
    (hmeas : AEStronglyMeasurable (fun z : Ω × (ℝ × ℝ) =>
      (proposalStrip r).indicator (fun xy => u z.1 xy.1 * v z.1 xy.2) z.2)
        (Q.prod ((volume : Measure ℝ).prod volume)))
    (hLM : Integrable (fun z : Ω × (ℝ × ℝ) =>
      (proposalStrip r).indicator (fun xy => L z.1 xy.1 * M z.1 xy.2) z.2)
        (Q.prod ((volume : Measure ℝ).prod volume)))
    (hlaw : p ≤ ∫ ω, ∫ xy,
      (proposalStrip r).indicator (fun xy => u ω xy.1 * v ω xy.2) xy
        ∂(volume : Measure ℝ).prod volume ∂Q) :
    p ≤ ∫ a in Icc (-1 : ℝ) 1, ∫ b in Icc (-1 : ℝ) 1 ∩ Icc (a - r) (a + r),
      ∫ ω, L ω a * M ω b ∂Q := by
  let F (z : Ω × (ℝ × ℝ)) :=
    (proposalStrip r).indicator (fun xy => u z.1 xy.1 * v z.1 xy.2) z.2
  let G (z : Ω × (ℝ × ℝ)) :=
    (proposalStrip r).indicator (fun xy => L z.1 xy.1 * M z.1 xy.2) z.2
  have hF (z : Ω × (ℝ × ℝ)) : 0 ≤ F z := by
    classical
    simp only [F, indicator_apply]
    split
    · exact mul_nonneg (hu _ _).1 (hv _ _).1
    · exact le_rfl
  have hFG (z : Ω × (ℝ × ℝ)) : F z ≤ G z := by
    classical
    simp only [F, G, indicator_apply]
    split
    · exact mul_le_mul (hu _ _).2 (hv _ _).2 (hv _ _).1 ((hu _ _).1.trans (hu _ _).2)
    · exact le_rfl
  have hFi : Integrable F (Q.prod ((volume : Measure ℝ).prod volume)) :=
    hLM.mono' hmeas (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hF z)]; exact hFG z)
  let g (xy : ℝ × ℝ) := ∫ ω, L ω xy.1 * M ω xy.2 ∂Q
  have hGg (xy : ℝ × ℝ) : (∫ ω, G (ω, xy) ∂Q) = (proposalStrip r).indicator g xy := by
    classical
    by_cases h : xy ∈ proposalStrip r <;> simp [G, g, indicator_apply, h]
  have hgi : Integrable ((proposalStrip r).indicator g) ((volume : Measure ℝ).prod volume) := by
    change Integrable (fun xy => (proposalStrip r).indicator g xy) _
    simp_rw [← hGg]
    exact hLM.integral_prod_right
  calc
    _ ≤ ∫ ω, ∫ xy, F (ω, xy) ∂(volume : Measure ℝ).prod volume ∂Q := hlaw
    _ = ∫ z, F z ∂Q.prod ((volume : Measure ℝ).prod volume) := (integral_prod F hFi).symm
    _ ≤ ∫ z, G z ∂Q.prod ((volume : Measure ℝ).prod volume) := integral_mono hFi hLM hFG
    _ = ∫ xy, ∫ ω, G (ω, xy) ∂Q ∂(volume : Measure ℝ).prod volume := integral_prod_symm G hLM
    _ = _ := by simp_rw [hGg]; exact integral_strip_eq_iterated r g hgi

/-- Spatial density from the archived screening rule. -/
noncomputable def screenedProposalDensity (L ζ : ℝ → ℝ) (x : ℝ) : ℝ :=
  L x / (1 + ∫ v in Icc (-1 : ℝ) 1, L v) * ζ x

/-- The archived factor `1 + J` makes the screened spatial density a
subprobability and preserves domination by the unscreened density. -/
theorem screened_density_subprobability (L ζ : ℝ → ℝ)
    (hL : IntegrableOn L (Icc (-1 : ℝ) 1)) (hζ : Measurable ζ)
    (hL₀ : ∀ x, 0 ≤ L x) (hζ₀ : ∀ x, 0 ≤ ζ x) (hζ₁ : ∀ x, ζ x ≤ 1) :
    (∀ x, 0 ≤ screenedProposalDensity L ζ x ∧ screenedProposalDensity L ζ x ≤ L x) ∧
      IntegrableOn (screenedProposalDensity L ζ) (Icc (-1 : ℝ) 1) ∧
      (∫ x in Icc (-1 : ℝ) 1, screenedProposalDensity L ζ x) ≤ 1 := by
  let J := ∫ x in Icc (-1 : ℝ) 1, L x
  let density := screenedProposalDensity L ζ
  have hJ : 0 ≤ J := integral_nonneg hL₀
  have hden : 0 < 1 + J := by positivity
  have hupper (x : ℝ) : density x ≤ L x / (1 + J) := by
    change L x / (1 + J) * ζ x ≤ L x / (1 + J)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hζ₁ x) (div_nonneg (hL₀ x) hden.le)
  have hnonneg (x : ℝ) : 0 ≤ density x := mul_nonneg (div_nonneg (hL₀ x) hden.le) (hζ₀ x)
  have hb (x : ℝ) : density x ≤ L x :=
    (hupper x).trans (div_le_self (hL₀ x) (by linarith))
  have hi : IntegrableOn density (Icc (-1 : ℝ) 1) :=
    hL.mono' ((hL.div_const _).1.mul hζ.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hnonneg x)]; exact hb x)
  refine ⟨fun x => ⟨hnonneg x, hb x⟩, hi, ?_⟩
  calc
    _ ≤ ∫ x in Icc (-1 : ℝ) 1, L x / (1 + J) :=
      integral_mono hi (hL.div_const _) hupper
    _ = J / (1 + J) := integral_div _ _
    _ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)

end SBM.SelectionPacking
