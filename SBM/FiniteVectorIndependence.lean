import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set MeasurableSpace Filter
open scoped ENNReal

namespace SBM

/-- To show a finite real vector is independent of a sigma algebra,
it suffices to show the same for each real linear combination. -/
theorem indep_finVector_of_linear {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {n : ℕ}
    {X : Ω → Fin n → ℝ} (hX : Measurable X)
    (hlinear : ∀ a : Fin n → ℝ,
      Indep ((borel ℝ).comap (fun ω => ∑ i, a i * X ω i)) m μ) :
    Indep ((inferInstance : MeasurableSpace (Fin n → ℝ)).comap X) m μ := by
  classical
  have hrestrict (A : Set Ω) (hA : MeasurableSet[m] A) :
      (μ.restrict A).map X = μ A • μ.map X := by
    have hAm := hm A hA
    letI := (μ.map X).smul_finite (measure_ne_top μ A)
    apply Measure.ext_of_charFunDual
    funext L
    simp only [charFunDual_eq_charFun_map_one]
    rw [Measure.map_map L.continuous.measurable hX, Measure.map_smul,
      Measure.map_map L.continuous.measurable hX]
    congr 1
    let a (i : Fin n) := L (Pi.single i 1)
    have hform : (L : (Fin n → ℝ) → ℝ) ∘ X = (fun ω => ∑ i, a i * X ω i) := by
      funext ω
      have he (i : Fin n) : Pi.single i (X ω i) = X ω i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        ext j
        by_cases h : i = j
        · subst j
          simp
        · simp [h]
      have he' := map_sum L (fun i => Pi.single i (X ω i)) Finset.univ
      simp only [Finset.univ_sum_single] at he'
      simpa only [Function.comp_apply, he, map_smul, smul_eq_mul, a, mul_comm] using he'
    have hI : Indep ((borel ℝ).comap (L ∘ X)) m μ := hform ▸ hlinear a
    ext B hB
    have hXm : Measurable (L ∘ X) := L.continuous.measurable.comp hX
    rw [Measure.map_apply hXm hB, Measure.restrict_apply' hAm, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hXm hB, (Indep_iff _ _ _).mp hI _ _
        (measurableSet_comap.mpr ⟨B, hB, rfl⟩) hA, mul_comm]
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp hB
  have h := congrArg (fun ν : Measure (Fin n → ℝ) => ν D) (hrestrict A hA)
  change ((μ.restrict A).map X) D = (μ A • μ.map X) D at h
  rw [Measure.map_apply hX hD, Measure.restrict_apply' (hm A hA), Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hX hD, mul_comm] at h
  exact h

/-- Modifying a measurable vector almost surely leaves independence
of its generated sigma algebra unchanged. -/
theorem indep_comap_congr_ae {Ω E : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] {μ : Measure Ω} {X Y : Ω → E}
    (hI : Indep (mE.comap Y) m μ) (hXY : X =ᵐ[μ] Y) :
    Indep (mE.comap X) m μ := by
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp hB
  have hpre := hXY.preimage D
  calc
    _ = μ (Y ⁻¹' D ∩ A) := measure_congr (hpre.inter (EventuallyEq.refl _ A))
    _ = μ (Y ⁻¹' D) * μ A :=
      (Indep_iff _ _ _).mp hI _ A (measurableSet_comap.mpr ⟨D, hD, rfl⟩) hA
    _ = _ := congrArg (fun p => p * μ A) (measure_congr hpre.symm)

end SBM
