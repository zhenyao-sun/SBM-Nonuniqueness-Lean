import SBM.SelectionSourceBudget
import SBM.WalshCrossRate

open MeasureTheory Set
open SBM.SelectionSourceBudget

namespace SBM

/-- Centering a physical source slab is an exact translation of its
space-time integral, including a restricted spatial region. -/
theorem integral_sourceWindow_translate {a t x : ℝ} (ha : 0 ≤ a) {A : Set ℝ}
    (hA : MeasurableSet A) {f : SpaceTime → ℝ} (hf : Measurable f) :
    (∫ z in Ioc a (a+t) ×ˢ ((fun y => y-x) ⁻¹' A), f z ∂intensity) =
      ∫ z in sourceWindow t A, f (a+z.1,x+z.2) ∂sourceVolume := by
  let T (z : SpaceTime) := (a+z.1,x+z.2)
  let E := Ioc a (a+t) ×ˢ ((fun y => y-x) ⁻¹' A)
  have hT : MeasurePreserving T sourceVolume sourceVolume :=
    (measurePreserving_add_left volume a).prod (measurePreserving_add_left volume x)
  have hE : MeasurableSet E := measurableSet_Ioc.prod ((measurable_id.sub measurable_const) hA)
  have hSet : T ⁻¹' E = sourceWindow t A := by
    ext z
    change (a+z.1,x+z.2) ∈ Ioc a (a+t) ×ˢ ((fun y => y-x) ⁻¹' A) ↔ z ∈ Ioc 0 t ×ˢ A
    simp only [mem_prod, mem_Ioc, mem_preimage, lt_add_iff_pos_right, add_le_add_iff_left]
    rw [add_comm x z.2, add_sub_cancel_right]
  have hPos : E ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨ha.trans_lt hz.1.1,mem_univ _⟩
  have hRest : intensity.restrict E = sourceVolume.restrict E := by
    have hBase : intensity = sourceVolume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
      unfold sourceVolume
      rw [← Measure.prod_restrict, Measure.restrict_univ, intensity_eq_prod]
    rw [hBase, Measure.restrict_restrict hE, inter_eq_left.mpr hPos]
  have hMap : (sourceVolume.restrict (sourceWindow t A)).map T = sourceVolume.restrict E := by
    rw [← hSet, ← Measure.restrict_map hT.measurable hE, hT.map_eq]
  change (∫ z, f z ∂intensity.restrict E) = ∫ z, f (T z) ∂sourceVolume.restrict (sourceWindow t A)
  rw [hRest,← hMap]
  exact integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable

end SBM
