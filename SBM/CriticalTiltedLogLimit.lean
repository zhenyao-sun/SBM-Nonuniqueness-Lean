import SBM.CriticalTiltedLogTail
import SBM.ConditionalClippedRewardLimit

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

/-- Removing the lower clip gives the integrable upper-clipped
logarithmic growth increment. Its lower tail stays exponential. -/
theorem condExp_tilted_log_bounds
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (hD₀ : ∀ r ω, 0 ≤ D r ω) (hDT : (∫ ω, D T ω ∂P) = 1) {K : ℝ} (hK : 0 ≤ K) :
    let Q := likelihoodMeasure P (D T)
    let L (ω : Ω) := min K (Real.log (D t ω / D s ω))
    Integrable L Q ∧ ((fun _ : Ω => (-1 : ℝ)) ≤ᵐ[Q] Q[L | F s]) ∧
      (∀ u : ℝ, 0 ≤ u →
        Q[({ω | L ω < -u} : Set Ω).indicator (fun _ => (1 : ℝ)) | F s]
          ≤ᵐ[Q] fun _ => Real.exp (-u)) := by
  intro Q L
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  have hLm : Measurable L := (measurable_const.min (Real.measurable_log.comp
    (((hD.adapted t).mono (F.le t)).measurable.div ((hD.adapted s).mono (F.le s)).measurable)))
  have hClip (n : ℕ) :=
    (condExp_tilted_clipped_log_bounds F hD hst htT hD₀ hDT hK
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) n))).1
  have hLmean (n : ℕ) : (-1 : ℝ) ≤ ∫ ω, max (-(K + n)) (L ω) ∂Q := by
    have hi := integral_mono_ae (integrable_const (-1 : ℝ)) integrable_condExp (hClip n)
    change (-1 : ℝ) ≤ ∫ ω, max (-(K + n)) (L ω) ∂Q
    have he : (∫ ω, (-1 : ℝ) ∂Q) = -1 := by simp
    rw [he, integral_condExp (F.le s)] at hi
    exact hi
  have hLi : Integrable L Q := integrable_reward_of_clipped_lower_mean hLm hK
    (fun _ => min_le_left _ _) hLmean
  refine ⟨hLi, ?_, ?_⟩
  · have he := condExp_reward_ge_of_clipped (F.le s) hLi hK
      (G := univ) (L := -1) MeasurableSet.univ (fun n => (hClip n).mono fun _ he _ => he)
    exact he.mono fun ω hw => hw (mem_univ ω)
  · intro u hu
    let B := K + u + 1
    have hB : K ≤ B := by dsimp only [B]; linarith
    have hb : -B < -u := by dsimp only [B]; linarith
    have h := (condExp_tilted_clipped_log_bounds F hD hst htT hD₀ hDT hK hB).2 u hu
    have he : {ω | max (-B) (L ω) < -u} = {ω | L ω < -u} := by
      ext ω
      simp only [mem_setOf_eq, max_lt_iff, hb, true_and]
    rw [← he]
    exact h

end SBM
