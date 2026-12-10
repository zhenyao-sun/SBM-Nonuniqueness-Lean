import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set

namespace SBM

/-- The open time simplex with ordered coordinates. -/
def physicalBridgeOrderedMesh (n : ℕ) (a s : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, t i ∈ Ioo a s) ∧ StrictMono t}

theorem measurableSet_physicalBridgeOrderedMesh (n : ℕ) (a s : ℝ) :
    MeasurableSet (physicalBridgeOrderedMesh n a s) := by
  have h₁ : MeasurableSet {t : Fin n → ℝ | ∀ i, t i ∈ Ioo a s} := by
    simpa only [setOf_forall] using (MeasurableSet.iInter fun i : Fin n =>
      (measurable_pi_apply i) measurableSet_Ioo)
  have h₂ : MeasurableSet {t : Fin n → ℝ | StrictMono t} := by
    have he : {t : Fin n → ℝ | StrictMono t} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {t : Fin n → ℝ | t i < t j} := by
      ext t
      simp [StrictMono]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun (_ : i < j) =>
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  exact h₁.inter h₂

theorem snoc_mem_physicalBridgeOrderedMesh_iff {n : ℕ} {a s r : ℝ} {t : Fin n → ℝ} :
    Fin.snoc t r ∈ physicalBridgeOrderedMesh (n + 1) a s ↔
      r ∈ Ioo a s ∧ t ∈ physicalBridgeOrderedMesh n a r := by
  constructor
  · rintro ⟨h₀, h₁⟩
    refine ⟨by simpa using h₀ (Fin.last n), ⟨fun i => ⟨?_, ?_⟩, ?_⟩⟩
    · simpa only [Fin.snoc_castSucc] using (h₀ i.castSucc).1
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h₁ (Fin.castSucc_lt_last i)
    · intro i j hij
      simpa only [Fin.snoc_castSucc] using h₁ (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · rintro ⟨hr, ht, hmono⟩
    constructor
    · intro i
      refine Fin.lastCases (motive := fun k => (@Fin.snoc n (fun _ => ℝ) t r) k ∈ Ioo a s) ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hr
      · simpa only [Fin.snoc_castSucc] using And.intro (ht j).1 ((ht j).2.trans hr.2)
    · intro i j
      refine Fin.lastCases (motive := fun j => i < j → (@Fin.snoc n (fun _ => ℝ) t r) i < (@Fin.snoc n (fun _ => ℝ) t r) j)
        ?_ (fun j => ?_) j
      · refine Fin.lastCases (motive := fun i => i < Fin.last n →
          (@Fin.snoc n (fun _ => ℝ) t r) i < (@Fin.snoc n (fun _ => ℝ) t r) (Fin.last n)) ?_ (fun k => ?_) i
        · exact fun h => (lt_irrefl _ h).elim
        · intro _
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (ht k).2
      · refine Fin.lastCases (motive := fun i => i < j.castSucc →
          (@Fin.snoc n (fun _ => ℝ) t r) i < (@Fin.snoc n (fun _ => ℝ) t r) j.castSucc) ?_ (fun k => ?_) i
        · exact fun h => ((not_lt_of_ge (Fin.le_last j.castSucc)) h).elim
        · intro hik
          simpa only [Fin.snoc_castSucc] using hmono (Fin.castSucc_lt_castSucc_iff.mp hik)

/-- The last-coordinate Fubini rule on the ordered time simplex. -/
theorem integral_physicalBridgeOrderedMesh_succ {n : ℕ} {a s : ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ}
    (hi : IntegrableOn f (physicalBridgeOrderedMesh (n + 1) a s)) :
    (∫ t in physicalBridgeOrderedMesh (n + 1) a s, f t) =
      ∫ r in Ioo a s, ∫ p in physicalBridgeOrderedMesh n a r, f (Fin.snoc p r) := by
  let S := physicalBridgeOrderedMesh (n + 1) a s
  have hS : MeasurableSet S := measurableSet_physicalBridgeOrderedMesh _ _ _
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have he (p : ℝ × (Fin n → ℝ)) : e p = Fin.snoc p.2 p.1 := by
    change @Fin.insertNth n (fun _ => ℝ) (Fin.last n) p.1 p.2 = _
    exact Fin.insertNth_last _ _
  have hpres : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
    simpa only [e, Measure.volume_eq_prod] using h
  have hI : Integrable (S.indicator f ∘ e) ((volume : Measure ℝ).prod volume) :=
    (hpres.integrable_comp_emb e.measurableEmbedding).mpr (hi.integrable_indicator hS)
  rw [← integral_indicator hS, ← hpres.integral_comp']
  change (∫ p, (S.indicator f ∘ e) p ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod _ hI]
  have hh (r : ℝ) :
      (∫ p, S.indicator f (e (r, p))) =
        (Ioo a s).indicator (fun r => ∫ p in physicalBridgeOrderedMesh n a r, f (Fin.snoc p r)) r := by
    by_cases hr : r ∈ Ioo a s
    · rw [indicator_of_mem hr, ← integral_indicator (measurableSet_physicalBridgeOrderedMesh _ _ _)]
      exact integral_congr_ae (ae_of_all _ fun p => by
        dsimp only
        rw [he]
        by_cases hp : p ∈ physicalBridgeOrderedMesh n a r
        · rw [indicator_of_mem (snoc_mem_physicalBridgeOrderedMesh_iff.mpr ⟨hr, hp⟩), indicator_of_mem hp]
        · rw [indicator_of_notMem (fun h => hp (snoc_mem_physicalBridgeOrderedMesh_iff.mp h).2),
            indicator_of_notMem hp])
    · rw [indicator_of_notMem hr]
      calc
        _ = ∫ _ : Fin n → ℝ, (0 : ℝ) := integral_congr_ae (ae_of_all _ fun p => by
          dsimp only
          rw [he, indicator_of_notMem (fun h => hr (snoc_mem_physicalBridgeOrderedMesh_iff.mp h).1)])
        _ = _ := integral_zero _ _
  simp_rw [Function.comp_apply, hh, integral_indicator measurableSet_Ioo]

end SBM
