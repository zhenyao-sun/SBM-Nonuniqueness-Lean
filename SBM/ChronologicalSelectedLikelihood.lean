import SBM.ChronologicalSourceCentering
import SBM.SelectedScreenLikelihoodTransfer

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Restricting a chronological reference experiment to a selected
event and observing an endpoint-measurable quantity depends only
on the density factors completed by that endpoint. -/
theorem chronologicalConditionalLaw_map_past {S : Type} [mS : MeasurableSpace S]
    (F : Filtration ℝ mΩ) (clock : ℕ → ℝ) (hClock : Monotone clock)
    (L : ℕ → Ω → ℝ) (hL : ∀ k, Measurable[F (clock (k + 1))] (L k))
    (hBound : ∀ k, ∀ᵐ ω ∂P, L k ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hMean : ∀ k, P[L k | F (clock k)] =ᵐ[P] 1)
    {i n : ℕ} (hi : i ≤ n)
    {E : Set Ω} (hE : MeasurableSet[F (clock i)] E)
    {Z : Ω → S} (hZ : Measurable[F (clock i)] Z) :
    (((likelihoodMeasure P (chronologicalDensity L n))[|E]).map Z) =
      (((likelihoodMeasure P (chronologicalDensity L i))[|E]).map Z) := by
  let Q := likelihoodMeasure P (chronologicalDensity L n)
  let R := likelihoodMeasure P (chronologicalDensity L i)
  have hObs {A : Set Ω} (hA : MeasurableSet[F (clock i)] A) : Q A = R A :=
    chronologicalLikelihood_apply_past F clock hClock L hL hBound hMean hi hA
  have hZm : @Measurable Ω S mΩ mS Z := hZ.mono (F.le _) le_rfl
  apply Measure.ext
  intro A hA
  change (Q[|E]).map Z A = (R[|E]).map Z A
  rw [Measure.map_apply hZm hA, Measure.map_apply hZm hA,
    cond_apply (F.le _ _ hE), cond_apply (F.le _ _ hE), hObs hE, hObs (hE.inter (hZ hA))]

/-- The next likelihood factor changes selected nonnegative moments
by at most its own bound, regardless of the number of earlier tilted
slots. This uses the original selection probability under both laws. -/
theorem chronological_selected_moment_le
    (F : Filtration ℝ mΩ) (clock : ℕ → ℝ) (hClock : Monotone clock)
    (L : ℕ → Ω → ℝ) (hL : ∀ k, Measurable[F (clock (k + 1))] (L k))
    (hBound : ∀ k, ∀ᵐ ω ∂P, L k ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hMean : ∀ k, P[L k | F (clock k)] =ᵐ[P] 1)
    (i : ℕ) {E : Set Ω} (hE : MeasurableSet[F (clock i)] E)
    {X : Ω → ℝ} :
    let Q := likelihoodMeasure P (chronologicalDensity L i)
    let R := likelihoodMeasure P (chronologicalDensity L (i + 1))
    Integrable X Q[|E] → 0 ≤ᵐ[Q[|E]] X →
    Integrable X R[|E] ∧ (∫ ω, X ω ∂R[|E]) ≤ (3 / 2) * ∫ ω, X ω ∂Q[|E] := by
  intro Q R hX hX₀
  have hEq : R E = Q E :=
    chronologicalLikelihood_apply_past F clock hClock L hL hBound hMean (Nat.le_succ i) hE
  have hm (j : ℕ) : Measurable (chronologicalDensity L j) :=
    Finset.measurable_prod _ fun k _ => (hL k).mono (F.le _) le_rfl
  have hR : R = (likelihoodMeasure P (chronologicalDensity L i)).withDensity
      (fun ω => ENNReal.ofReal (L i ω)) := by
    unfold R likelihoodMeasure
    rw [← withDensity_mul P (hm i).ennreal_ofReal ((hL i).mono (F.le _) le_rfl).ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [chronologicalDensity_mem_Icc L hBound i, hBound i] with ω hω hω'
    change ENNReal.ofReal (chronologicalDensity L (i + 1) ω) =
      ENNReal.ofReal (chronologicalDensity L i ω) * ENNReal.ofReal (L i ω)
    rw [show chronologicalDensity L (i + 1) ω = chronologicalDensity L i ω * L i ω from
      Finset.prod_range_succ _ _,
      ENNReal.ofReal_mul (le_trans (by positivity) hω.1)]
  have hAbs : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hDom : R ≤ ENNReal.ofReal (3 / 2 : ℝ) • Q := by
    rw [hR]
    exact likelihoodMeasure_le_smul (hAbs.ae_le ((hBound i).mono fun _ h => h.2))
  have hQR : R[|E] ≤ ENNReal.ofReal (3 / 2 : ℝ) • Q[|E] := by
    change (R E)⁻¹ • R.restrict E ≤ ENNReal.ofReal (3 / 2 : ℝ) • ((Q E)⁻¹ • Q.restrict E)
    rw [hEq]
    calc
      _ ≤ (Q E)⁻¹ • (ENNReal.ofReal (3 / 2 : ℝ) • Q).restrict E := by
        intro A
        simp only [Measure.smul_apply, smul_eq_mul]
        exact mul_le_mul_left' (Measure.restrict_mono le_rfl hDom A) _
      _ = _ := by rw [Measure.restrict_smul, smul_comm]
  have hI := hX.smul_measure (c := ENNReal.ofReal (3 / 2 : ℝ)) ENNReal.ofReal_ne_top
  refine ⟨hI.mono_measure hQR, (integral_mono_measure hQR ?_ hI).trans_eq ?_⟩
  · exact hX₀.filter_mono (Measure.ae_smul_measure_le _)
  · rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2), smul_eq_mul]

end SBM
