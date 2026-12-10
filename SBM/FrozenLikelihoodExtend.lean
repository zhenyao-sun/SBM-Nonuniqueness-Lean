import SBM.RegularizedFrozenGapLikelihood

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- A martingale on a time slab with deterministic initial value
extends to the original filtration by holding that value before the
slab and holding its last value after the slab. -/
theorem martingale_extend_const_at_interval (F : Filtration ℝ mΩ)
    {a T : ℝ} (haT : a ≤ T)
    {D : Icc a T → Ω → ℝ}
    (hD : Martingale D ⟨fun r => F r, fun _ _ h => F.mono h, fun r => F.le r⟩ P)
    {z : ℝ} (hInit : D ⟨a, le_rfl, haT⟩ =ᵐ[P] fun _ => z) :
    Martingale (fun r => if hr : a ≤ r then D ⟨min r T, le_min hr haT, min_le_right _ _⟩
      else fun _ => z) F P := by
  let ℱ : Filtration (Icc a T) mΩ := ⟨fun r => F r, fun _ _ h => F.mono h, fun r => F.le r⟩
  change Martingale D ℱ P at hD
  let start : Icc a T := ⟨a, le_rfl, haT⟩
  let clock (r : ℝ) (hr : a ≤ r) : Icc a T := ⟨min r T, le_min hr haT, min_le_right _ _⟩
  let L (r : ℝ) := if hr : a ≤ r then D (clock r hr) else fun _ : Ω => z
  have hL (r : ℝ) (hr : a ≤ r) : L r = D (clock r hr) := dif_pos hr
  have hL' (r : ℝ) (hr : ¬a ≤ r) : L r = fun _ => z := dif_neg hr
  have hClock (r : ℝ) (hr : a ≤ r) : (clock r hr : ℝ) ≤ r := min_le_left _ _
  have hEnd (r : ℝ) (hr : a ≤ r) (hTr : T ≤ r) : clock r hr = ⟨T, haT, le_rfl⟩ := by
    apply Subtype.ext
    exact min_eq_right hTr
  have hStop (r : ℝ) (hr : a ≤ r) (hrT : r ≤ T) : (clock r hr : ℝ) = r := min_eq_left hrT
  have hAdapt (r : ℝ) : StronglyMeasurable[F r] (L r) := by
    by_cases hr : a ≤ r
    · rw [hL r hr]
      exact (hD.adapted (clock r hr)).mono (F.mono (hClock r hr))
    · rw [hL' r hr]
      exact stronglyMeasurable_const
  have hInt (r : ℝ) : Integrable (L r) P := by
    by_cases hr : a ≤ r
    · rw [hL r hr]
      exact hD.integrable _
    · rw [hL' r hr]
      exact integrable_const z
  change Martingale L F P
  refine ⟨hAdapt, fun s t hst => ?_⟩
  by_cases hs : a ≤ s
  · have ht : a ≤ t := hs.trans hst
    by_cases hsT : s ≤ T
    · have hst' : clock s hs ≤ clock t ht := min_le_min hst le_rfl
      have he := hD.condExp_ae_eq hst'
      change P[D (clock t ht) | F (clock s hs : ℝ)] =ᵐ[P] D (clock s hs) at he
      rw [hStop s hs hsT] at he
      simpa only [hL s hs, hL t ht] using he
    · have he : L t = L s := by rw [hL t ht, hL s hs, hEnd t ht ((le_of_not_ge hsT).trans hst),
        hEnd s hs (le_of_not_ge hsT)]
      rw [he, condExp_of_stronglyMeasurable (F.le s) (hAdapt s) (hInt s)]
  · by_cases ht : a ≤ t
    · have hs' : s ≤ a := le_of_not_ge hs
      have hsa : start ≤ clock t ht := (clock t ht).property.1
      have ha := (condExp_congr_ae (ae_of_all _ (congrFun (hL t ht)))).trans (hD.condExp_ae_eq hsa)
      change P[L t | F a] =ᵐ[P] D start at ha
      rw [hL' s hs]
      calc
        P[L t | F s] =ᵐ[P] P[P[L t | F a] | F s] := (condExp_condExp_of_le (F.mono hs') (F.le a)).symm
        _ =ᵐ[P] P[(fun _ => z) | F s] := condExp_congr_ae (ha.trans hInit)
        _ = fun _ => z := condExp_const (F.le s) _
    · rw [hL' t ht, hL' s hs, condExp_const (F.le s)]

end SBM
