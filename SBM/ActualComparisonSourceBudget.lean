import SBM.SelectedSourceWindowTransport
import SBM.CanonicalTerminalFutureSource

open MeasureTheory Set Filter
open SBM.SelectionSourceBudget

namespace SBM

set_option maxHeartbeats 1800000 in
/-- Transfer the packed source bounds back to the actual physical
four-field variation. A diffusive recentering only enlarges the
spatial multiplier by one unit. -/
theorem actual_comparison_source_budgets
    {m β K₁ K₂ : ℝ} {n i : ℕ}
    (H₁ : History m β K₁ n i) (H₂ : History m β K₂ n i)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hβ : 0 ≤ β)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hnorm : (n : ℝ)*m ≤ 1/4)
    {a center center' : ℝ} (ha : 0 ≤ a) (hCenter : |center'-center| ≤ Real.sqrt m)
    {S : SpaceTime → ℝ} (hS : Measurable S) (hSI : Integrable S intensity)
    (hEq : ∀ r x, a < r → |S (r,x)| = comparisonSource H₁ H₂ (r-a,x-center))
    {t θ L : ℝ} (ht : 0 ≤ t) (hTop : t ≤ 1-m) (hθ : θ ≤ 1/2) (hL : 1 ≤ L) :
    (∫ z in Ioc a (a+t) ×ˢ (univ : Set ℝ), |S z| ∂intensity) ≤ 1/2 ∧
    (∫ z in Ioc a (a+t) ×ˢ {x : ℝ | |x-center'| ≤ L * responseRadius m t θ}, |S z| ∂intensity) ≤
      (K₁+K₂) * (2 * (L+3)) ^ β * (m+t) ^ (θ*β) := by
  let C := comparisonSource H₁ H₂
  let R := responseRadius m t θ
  have hC : Integrable C sourceVolume := comparisonSource_integrable H₁ H₂
  have hC₀ : ∀ z, 0 ≤ C z := comparisonSource_nonneg H₁ H₂
  have hWin (v : ℝ) (hv : 0 ≤ v) (A : Set ℝ) (hA : MeasurableSet A) :
      (∫ z in Ioc a (a+v) ×ˢ ((fun x => x-center) ⁻¹' A), |S z| ∂intensity) =
        ∫ z in sourceWindow v A, C z ∂sourceVolume := by
    rw [integral_sourceWindow_translate ha hA hS.abs]
    apply setIntegral_congr_fun (measurableSet_Ioc.prod hA)
    intro z hz
    change |S (a+z.1,center+z.2)| = C z
    rw [hEq _ _ (lt_add_of_pos_right _ hz.1.1), add_sub_cancel_left, add_sub_cancel_left]
  have hR : Real.sqrt m ≤ R := by
    have hPos := add_pos_of_pos_of_nonneg hm ht
    have h1 : m+t ≤ 1 := by linarith
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow hm.le (le_add_of_nonneg_right ht) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge hPos h1 hθ)
  have hL' : 1 ≤ L+1 := by linarith
  have hBudget := comparisonSource_budgets H₁ H₂ hm hm₁ hβ hK₁ hK₂ hnorm ht hTop hθ hL'
  constructor
  · have h := hWin t ht univ MeasurableSet.univ
    rw [preimage_univ] at h
    rw [h]
    have hA : sourceWindow t univ ⊆ sourceWindow (1-m) univ :=
      Set.prod_mono (Ioc_subset_Ioc_right hTop) le_rfl
    refine (setIntegral_mono_set hC.integrableOn (ae_of_all _ hC₀) hA.eventuallyLE).trans ?_
    rw [integral_sourceWindow _ hC (sub_nonneg.mpr hm₁) univ]
    simpa only [setIntegral_univ, C] using hBudget.1
  · let A := Icc (-((L+1)*R)) ((L+1)*R)
    have hSub : {x : ℝ | |x-center'| ≤ L*R} ⊆ (fun x => x-center) ⁻¹' A := by
      intro x hx
      have hT := abs_add_le (x-center') (center'-center)
      rw [sub_add_sub_cancel] at hT
      change |x-center'| ≤ L*R at hx
      change x-center ∈ A
      exact abs_le.mp (by linarith)
    have h := hWin t ht A measurableSet_Icc
    refine (setIntegral_mono_set hSI.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
      (Set.prod_mono le_rfl hSub).eventuallyLE).trans ?_
    rw [h, integral_sourceWindow _ hC ht A]
    have he : L + 1 + 2 = L + 3 := by ring
    simpa only [A,R,he] using hBudget.2

end SBM
