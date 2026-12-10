import SBM.SelectionContinuousOptionalSampling
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Filter Set
open scoped Topology

namespace SBM.SelectionBackwardStoppedCompensation

open SBM.SelectionContinuousOptionalSampling

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ m₀}

theorem condExp_increment_zero {M : ℝ → Ω → ℝ} (hM : Martingale M F P)
    {s t : ℝ} (hst : s ≤ t) :
    P[(M t-M s)|F s] =ᵐ[P] 0 := by
  refine (condExp_sub (hM.integrable t) (hM.integrable s) (F s)).trans ?_
  filter_upwards [hM.condExp_ae_eq hst,hM.condExp_ae_eq (le_refl s)] with ω ht hs
  simp only [Pi.sub_apply,ht,hs,sub_self,Pi.zero_apply]

/-- Exact conditional cross isometry from the compensated product martingale.
Use `N = M` for the conditional square. -/
theorem condExp_cross_increment_sub_compensator_zero
    {M N C : ℝ → Ω → ℝ} (hM : Martingale M F P) (hN : Martingale N F P)
    (hC : Martingale (fun t ω => M t ω*N t ω-C t ω) F P)
    {s t : ℝ} (hst : s ≤ t) (hMs : MemLp (M s) 2 P) (hMt : MemLp (M t) 2 P)
    (hNs : MemLp (N s) 2 P) (hNt : MemLp (N t) 2 P) :
    P[(fun ω => (M t ω-M s ω)*(N t ω-N s ω)-(C t ω-C s ω))|F s] =ᵐ[P] 0 := by
  let G (r : ℝ) (ω : Ω) := M r ω * N r ω - C r ω
  let U := M t-M s
  let V := N t-N s
  let R := M s*V
  let S := N s*U
  have hRi : Integrable R P := hMs.integrable_mul (hNt.sub hNs)
  have hSi : Integrable S P := hNs.integrable_mul (hMt.sub hMs)
  have hg : Integrable (G t-G s) P := (hC.integrable t).sub (hC.integrable s)
  have hr : P[R|F s] =ᵐ[P] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable s) hRi
      ((hN.integrable t).sub (hN.integrable s))).trans ?_
    filter_upwards [condExp_increment_zero hN hst] with ω hw
    change (P[V|F s]) ω = 0 at hw
    simp only [Pi.mul_apply,hw,Pi.zero_apply,mul_zero]
  have hs : P[S|F s] =ᵐ[P] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left (hN.stronglyMeasurable s) hSi
      ((hM.integrable t).sub (hM.integrable s))).trans ?_
    filter_upwards [condExp_increment_zero hM hst] with ω hw
    change (P[U|F s]) ω = 0 at hw
    simp only [Pi.mul_apply,hw,Pi.zero_apply,mul_zero]
  have he : (fun ω => (M t ω-M s ω)*(N t ω-N s ω)-(C t ω-C s ω)) = G t-G s-R-S := by
    funext ω
    simp only [G,R,S,U,V,Pi.sub_apply,Pi.mul_apply]
    ring
  rw [he]
  refine (condExp_sub (hg.sub hRi) hSi (F s)).trans ?_
  filter_upwards [condExp_sub hg hRi (F s),condExp_increment_zero hC hst,hr,hs]
    with ω h₁ h₂ h₃ h₄
  change (P[G t-G s-R|F s]) ω - (P[S|F s]) ω = 0
  change (P[G t-G s|F s]) ω = 0 at h₂
  simp only [h₁,Pi.sub_apply,h₂,h₃,h₄,Pi.zero_apply,sub_zero]

/-- Optional sampling preserves each of the two martingales and their
exact quadratic and cross compensations. -/
theorem stopped_backward_martingales [IsFiniteMeasure P] {M N A C : ℝ → Ω → ℝ}
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hA : Martingale (fun t ω => M t ω^2-A t ω) F P)
    (hC : Martingale (fun t ω => M t ω*N t ω-C t ω) F P)
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (hNc : ∀ ω, Continuous (fun t => N t ω))
    (hAc : ∀ ω, Continuous (fun t => A t ω)) (hCc : ∀ ω, Continuous (fun t => C t ω))
    {τ : Ω → ℝ} (hτ : IsStoppingTime F τ) :
    Martingale (stoppedProcess M τ) F P ∧ Martingale (stoppedProcess N τ) F P ∧
    Martingale (fun t ω => stoppedProcess M τ t ω^2-stoppedProcess A τ t ω) F P ∧
    Martingale (fun t ω => stoppedProcess M τ t ω*stoppedProcess N τ t ω-
      stoppedProcess C τ t ω) F P :=
  ⟨stoppedProcess_martingale hM hMc hτ,stoppedProcess_martingale hN hNc hτ,
    stoppedProcess_martingale hA (fun ω => ((hMc ω).pow 2).sub (hAc ω)) hτ,
    stoppedProcess_martingale hC (fun ω => ((hMc ω).mul (hNc ω)).sub (hCc ω)) hτ⟩

/-- An integral compensator stopped at `τ` is exactly the integral of the
original density cut at `τ`, including when the entire cell lies after the stop. -/
theorem stopped_primitive_sub_eq_integral_on {T s t τ : ℝ} {a : ℝ → ℝ}
    (ha : IntervalIntegrable a volume 0 T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hτ : 0 ≤ τ) :
    (∫ r in 0..min t τ, a r)-(∫ r in 0..min s τ, a r) =
      ∫ r in Ioc s t, (Iic τ).indicator a r := by
  have h₀ : 0 ≤ min s τ := le_min hs hτ
  have h₁ : min s τ ≤ min t τ := min_le_min_right _ hst
  have h₂ : min t τ ≤ T := (min_le_left _ _).trans ht
  have hI (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
      IntervalIntegrable a volume u v :=
    ha.mono_set (by
      rw [uIcc_of_le huv,uIcc_of_le (hs.trans (hst.trans ht))]
      exact Icc_subset_Icc hu hv)
  have he := intervalIntegral.integral_add_adjacent_intervals (hI 0 _ le_rfl h₀ (h₁.trans h₂))
    (hI _ _ h₀ h₁ h₂)
  rw [show (∫ r in 0..min t τ, a r)-(∫ r in 0..min s τ, a r) =
      ∫ r in min s τ..min t τ, a r by linarith only [he],
    intervalIntegral.integral_of_le h₁,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases hh : s ≤ τ
  · rw [min_eq_left hh]
    have heq : Ioc s (min t τ) = Iic τ ∩ Ioc s t := by
      ext r
      simp only [mem_inter_iff,mem_Ioc,mem_Iic,le_min_iff]
      tauto
    rw [heq]
  · have hlt : τ < s := lt_of_not_ge hh
    rw [min_eq_right hlt.le,min_eq_right (hlt.le.trans hst),Ioc_self]
    have he : Iic τ ∩ Ioc s t = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr =>
      (not_lt_of_ge (hr.1.trans hlt.le)) hr.2.1
    rw [he]

end SBM.SelectionBackwardStoppedCompensation
