import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Change measure by a nonnegative likelihood of mean one. -/
noncomputable def likelihoodMeasure (P : Measure Ω) (L : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal (L ω))

theorem likelihoodMeasure_isProbability {L : Ω → ℝ} (hL : Integrable L P)
    (hL₀ : 0 ≤ᵐ[P] L) (hmean : (∫ ω, L ω ∂P) = 1) :
    IsProbabilityMeasure (likelihoodMeasure P L) := by
  constructor
  rw [likelihoodMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hL hL₀, hmean, ENNReal.ofReal_one]

/-- A set integral at an observation time uses the conditional density
at that time. -/
theorem setIntegral_likelihoodMeasure [IsFiniteMeasure P] {ι : Type} [Preorder ι]
    (ℱ : Filtration ι mΩ) (t : ι) {L Z D : Ω → ℝ} {A : Set Ω}
    (hL : Measurable[mΩ] L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hZ : StronglyMeasurable[ℱ t] Z) (hLZ : Integrable (L * Z) P)
    (hD : D =ᵐ[P] P[L | ℱ t]) (hA : MeasurableSet[ℱ t] A) :
    (∫ ω in A, Z ω ∂likelihoodMeasure P L) = ∫ ω in A, D ω * Z ω ∂P := by
  have hA' : MeasurableSet[mΩ] A := ℱ.le t A hA
  rw [likelihoodMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    hL.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) Z hA']
  simp_rw [ENNReal.toReal_ofReal (hL₀ _), smul_eq_mul]
  calc
    _ = ∫ ω in A, P[L * Z | ℱ t] ω ∂P := (setIntegral_condExp (ℱ.le t) hLZ hA).symm
    _ = _ := by
      apply integral_congr_ae
      have heq := condExp_mul_of_stronglyMeasurable_right hZ hLZ hLi
      filter_upwards [heq.filter_mono (ae_mono Measure.restrict_le_self),
        hD.filter_mono (ae_mono Measure.restrict_le_self)] with ω h₁ h₂
      exact h₁.trans (congrArg (· * Z ω) h₂.symm)

/-- The finite-time Bayes transport used for the tilted noise. If the
conditional density times a process is a martingale under the original
measure, then the process is a martingale under the likelihood measure. -/
theorem martingale_likelihoodMeasure_of_mul {ι : Type} [Preorder ι]
    [IsFiniteMeasure P] (ℱ : Filtration ι mΩ) {L : Ω → ℝ}
    (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1) {X D : ι → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable[ℱ t] (X t))
    (hXi : ∀ t, Integrable (X t) (likelihoodMeasure P L))
    (hLXi : ∀ t, Integrable (L * X t) P)
    (hD : ∀ t, D t =ᵐ[P] P[L | ℱ t])
    (hDX : Martingale (fun t => D t * X t) ℱ P) :
    Martingale X ℱ (likelihoodMeasure P L) := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  change Martingale X ℱ Q
  refine ⟨hX, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hXi t) ?_ ?_ (hX s).aestronglyMeasurable
  · exact fun _ _ _ => (hXi s).integrableOn
  · intro A hA _
    calc
      (∫ ω in A, X s ω ∂Q) = ∫ ω in A, (D s * X s) ω ∂P :=
        setIntegral_likelihoodMeasure ℱ s hL hLi hL₀ (hX s) (hLXi s) (hD s) hA
      _ = ∫ ω in A, (D t * X t) ω ∂P := hDX.setIntegral_eq hst hA
      _ = _ := (setIntegral_likelihoodMeasure ℱ t hL hLi hL₀ (hX t) (hLXi t)
        (hD t) (ℱ.mono hst A hA)).symm

end SBM
