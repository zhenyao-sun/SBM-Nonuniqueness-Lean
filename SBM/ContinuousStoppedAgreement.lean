import SBM.RegularizedAgreementThroughStop

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- Continuous fields with fixed-site agreement before a stopping time
agree on the full stopped path, including the stopping time itself. -/
theorem ae_continuous_agreement_throughStop {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {T : ℝ} {u v : Field Ω}
    (hu : ∀ᵐ ω ∂P, ContinuousOn (fun p : SpaceTime => u ω p.1 p.2)
      (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hv : ∀ᵐ ω ∂P, ContinuousOn (fun p : SpaceTime => v ω p.1 p.2)
      (Icc 0 T ×ˢ (univ : Set ℝ)))
    (h₀ : ∀ᵐ ω ∂P, ∀ x, u ω 0 x = v ω 0 x)
    (heq : ∀ t > 0, t ≤ T → ∀ x, ∀ᵐ ω ∂P, t ≤ τ ω → u ω t x = v ω t x) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, t ≤ τ ω → ∀ x, u ω t x = v ω t x := by
  have hrat (q r : ℚ) : ∀ᵐ ω ∂P, 0 < (q : ℝ) → (q : ℝ) ≤ T → (q : ℝ) ≤ τ ω →
      u ω q r = v ω q r := by
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) ≤ T
    · exact (heq q hq.1 hq.2 r).mono fun ω h _ _ ht => h ht
    · exact Eventually.of_forall fun _ h₁ h₂ _ => (hq ⟨h₁, h₂⟩).elim
  filter_upwards [hu, hv, h₀, ae_all_iff.mpr (fun q => ae_all_iff.mpr (hrat q))]
    with ω huω hvω hzero hω t ht hτ x
  by_cases ht₀ : t = 0
  · simpa only [ht₀] using hzero x
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (fun h => ht₀ h.symm)
  have hr (r : ℚ) : u ω t r = v ω t r := by
    let S := Set.range (fun q : ℚ => (q : ℝ)) ∩ Ioo 0 t
    have hclose : closure S ⊆ Icc 0 T := by
      apply closure_minimal _ isClosed_Icc
      intro r hr
      exact ⟨hr.2.1.le, hr.2.2.le.trans ht.2⟩
    have htS : t ∈ closure S := by
      have hdense : Ioo 0 t ⊆ closure S := by
        simpa only [S, inter_comm] using Rat.denseRange_cast.open_subset_closure_inter
          (isOpen_Ioo (a := (0 : ℝ)) (b := t))
      apply closure_minimal hdense isClosed_closure
      rw [closure_Ioo ht'.ne]
      exact ⟨ht.1, le_rfl⟩
    have hU : ContinuousOn (fun s => u ω s r) (Icc 0 T) :=
      huω.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, mem_univ _⟩)
    have hV : ContinuousOn (fun s => v ω s r) (Icc 0 T) :=
      hvω.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, mem_univ _⟩)
    have hS : EqOn (fun s => u ω s r) (fun s => v ω s r) S := by
      rintro _ ⟨⟨q, rfl⟩, hq⟩
      exact hω q r hq.1 (hq.2.le.trans ht.2) (hq.2.le.trans hτ)
    exact le_antisymm
      (le_on_closure (fun s hs => (hS hs).le) (hU.mono hclose) (hV.mono hclose) htS)
      (le_on_closure (fun s hs => (hS hs).ge) (hV.mono hclose) (hU.mono hclose) htS)
  have hU : Continuous (u ω t) := huω.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
  have hV : Continuous (v ω t) := hvω.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
  have hR : EqOn (u ω t) (v ω t) (Set.range (fun r : ℚ => (r : ℝ))) := by
    rintro _ ⟨r, rfl⟩
    exact hr r
  exact hR.closure hU hV (Rat.denseRange_cast x)

end SBM
