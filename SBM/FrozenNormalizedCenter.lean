import SBM.NormalizedGapMeasure
import SBM.SelectionCenterDiscretization
import SBM.SelectionInitialLocalization

open MeasureTheory Set Filter
open SBM.SelectionInitialLocalization

namespace SBM

/-- A localized incoming gap keeps a uniform normalized exponential
moment when recentered within the finest diffusive radius. -/
theorem normalizedGap_gaussian_move_center_le {Ω : Type}
    {g : Ω → ℝ → ℝ} {E : Set Ω} {ω : Ω} (hE : ω ∈ E)
    (hg : Measurable (g ω)) (hgi : Integrable (g ω)) (hg₀ : ∀ x, 0 ≤ g ω x)
    {m b X center c C : ℝ} (hm : 0 < m) (hb : 0 ≤ b) (hc : 0 < c) (hC : 0 ≤ C)
    (hS : |X-center| ≤ Real.sqrt m) (hMass : c*m ≤ ∫ x, g ω x)
    (hWeight : Integrable (fun x => g ω x * gapWeight (2*b) m X x))
    (hBound : (∫ x, g ω x * gapWeight (2*b) m X x) ≤ C*m) :
    Integrable (gapWeight b m center) (normalizedGapMeasure g E ω) ∧
      (∫ x, gapWeight b m center x ∂normalizedGapMeasure g E ω) ≤ Real.exp (2*b)*C/c := by
  let φ := gapWeight b m center
  let ψ := gapWeight (2*b) m X
  have hφ : Measurable φ := by
    change Measurable (fun x : ℝ => Real.exp (b * (x-center)^2/m))
    fun_prop
  have hDom (x : ℝ) : φ x * g ω x ≤ Real.exp (2*b) * (g ω x * ψ x) := by
    calc
      _ ≤ (Real.exp (2*b) * ψ x) * g ω x :=
        mul_le_mul_of_nonneg_right (exp_gapWeight_move_center_le hm hb hS) (hg₀ x)
      _ = _ := by ring
  have hφI := (hWeight.const_mul (Real.exp (2*b))).mono'
    (hφ.mul hg).aestronglyMeasurable (ae_of_all _ fun x => by
      have hx : 0 ≤ φ x := Real.exp_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg hx (hg₀ x))]
      exact hDom x)
  have hM : 0 < ∫ x, g ω x := (mul_pos hc hm).trans_le hMass
  refine ⟨integrable_normalizedGapMeasure hg hg₀ hφI, ?_⟩
  rw [integral_normalizedGapMeasure hE hg hgi hg₀ hM]
  have hNumerator := integral_mono hφI (hWeight.const_mul (Real.exp (2*b))) hDom
  rw [integral_const_mul] at hNumerator
  have hB : (∫ x, φ x * g ω x) ≤ Real.exp (2*b) * (C*m) :=
    hNumerator.trans (mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _))
  apply (div_le_iff₀ hM).2
  refine hB.trans ?_
  calc
    _ = (Real.exp (2*b)*C/c) * (c*m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass (by positivity)

end SBM
