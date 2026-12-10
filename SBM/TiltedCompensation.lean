import SBM.TiltedMartingale
import SBM.WalshEnergy

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- Through-time density identities can be integrated over a
deterministic interval on either side of the change of measure. -/
theorem setIntegral_drift_likelihoodMeasure (ℱ : Filtration ℝ mΩ) {L : Ω → ℝ}
    (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1) {s t : ℝ} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (β D : Ω → ℝ → ℝ)
    (hβ : ∀ r ∈ Ioc s t, StronglyMeasurable[ℱ r] (fun ω => β ω r))
    (hLβ : ∀ᵐ r ∂volume.restrict (Ioc s t), Integrable (fun ω => L ω * β ω r) P)
    (hD : ∀ r ∈ Ioc s t, (fun ω => D ω r) =ᵐ[P] P[L | ℱ r])
    (hβi : Integrable (uncurry β) ((likelihoodMeasure P L).prod (volume.restrict (Ioc s t))))
    (hDβi : Integrable (fun z : Ω × ℝ => D z.1 z.2 * β z.1 z.2)
      (P.prod (volume.restrict (Ioc s t)))) :
    (∫ ω in A, (∫ r in s..t, β ω r) ∂likelihoodMeasure P L) =
      ∫ ω in A, (∫ r in s..t, D ω r * β ω r) ∂P := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  let ν : Measure ℝ := volume.restrict (Ioc s t)
  have hβA : Integrable (uncurry β) ((Q.restrict A).prod ν) := by
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict]
    exact hβi.integrableOn
  have hDβA : Integrable (uncurry fun ω r => D ω r * β ω r) ((P.restrict A).prod ν) := by
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict]
    exact hDβi.integrableOn
  simp_rw [intervalIntegral.integral_of_le hst]
  change (∫ ω, (∫ r, β ω r ∂ν) ∂Q.restrict A) =
    ∫ ω, (∫ r, D ω r * β ω r ∂ν) ∂P.restrict A
  rw [integral_integral_swap hβA, integral_integral_swap hDβA]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hLβ] with r hr hi
  exact setIntegral_likelihoodMeasure ℱ r hL hLi hL₀ (hβ r hr) hi
    (hD r hr) (ℱ.mono hr.1.le A hA)

/-- Transfer a compensated process across the likelihood when the
original product martingale and integrated compensator obey the
displayed identities. -/
theorem martingale_likelihoodMeasure_sub_of_compensated {ι : Type} [Preorder ι]
    (ℱ : Filtration ι mΩ) {L : Ω → ℝ}
    (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1) {X V D C : ι → Ω → ℝ}
    (hXm : ∀ t, StronglyMeasurable[ℱ t] (X t))
    (hVm : ∀ t, StronglyMeasurable[ℱ t] (V t))
    (hXi : ∀ t, Integrable (X t) (likelihoodMeasure P L))
    (hVi : ∀ t, Integrable (V t) (likelihoodMeasure P L))
    (hLXi : ∀ t, Integrable (L * X t) P)
    (hD : ∀ t, D t =ᵐ[P] P[L | ℱ t])
    (hCi : ∀ t, Integrable (C t) P)
    (hDX : Martingale (fun t => D t * X t - C t) ℱ P)
    (hVC : ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ ω in A, (V t - V s) ω ∂likelihoodMeasure P L) = ∫ ω in A, (C t - C s) ω ∂P) :
    Martingale (fun t => X t - V t) ℱ (likelihoodMeasure P L) := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  have hDXi (t : ι) : Integrable (D t * X t) P := by
    have h := (hDX.integrable t).add (hCi t)
    simpa only [sub_add_cancel] using h
  change Martingale (fun t => X t - V t) ℱ Q
  refine ⟨fun t => (hXm t).sub (hVm t), fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) ((hXi t).sub (hVi t))
    (fun _ _ _ => ((hXi s).sub (hVi s)).integrableOn) ?_
    ((hXm s).sub (hVm s)).aestronglyMeasurable
  intro A hA _
  have hM := hDX.setIntegral_eq hst hA
  simp only [Pi.sub_apply] at hM
  rw [integral_sub (hDXi s).integrableOn (hCi s).integrableOn,
    integral_sub (hDXi t).integrableOn (hCi t).integrableOn] at hM
  have hV := hVC s t hst A hA
  simp only [Pi.sub_apply] at hV ⊢
  rw [integral_sub (hVi t).integrableOn (hVi s).integrableOn,
    integral_sub (hCi t).integrableOn (hCi s).integrableOn] at hV
  have hXs := setIntegral_likelihoodMeasure ℱ s hL hLi hL₀ (hXm s) (hLXi s) (hD s) hA
  have hXt := setIntegral_likelihoodMeasure ℱ t hL hLi hL₀ (hXm t) (hLXi t)
    (hD t) (ℱ.mono hst A hA)
  rw [integral_sub (hXi s).integrableOn (hVi s).integrableOn,
    integral_sub (hXi t).integrableOn (hVi t).integrableOn]
  change (∫ ω in A, X s ω ∂Q) - (∫ ω in A, V s ω ∂Q) =
    (∫ ω in A, X t ω ∂Q) - (∫ ω in A, V t ω ∂Q)
  change (∫ ω in A, X s ω ∂Q) = ∫ ω in A, (D s * X s) ω ∂P at hXs
  change (∫ ω in A, X t ω ∂Q) = ∫ ω in A, (D t * X t) ω ∂P at hXt
  rw [hXs, hXt]
  linarith

end SBM
