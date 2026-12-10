import SBM.SelectionIntegratedSeparation

open Filter Function MeasureTheory Set ProbabilityTheory
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionSeparationProtocol

namespace SBM

/-- Reorder the finite sign coordinate and the spatial integration
without changing either law. -/
theorem measurePreserving_sign_spatial {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
    (μ : Measure B) [SFinite μ] (ν : Measure X) [SFinite ν] (n : ℕ) :
    MeasurePreserving (fun p : (B × X) × Signs n => ((p.2,p.1.1),p.1.2))
      ((μ.prod ν).prod (fairSigns n)) (((fairSigns n).prod μ).prod ν) := by
  exact (measurePreserving_prodAssoc (fairSigns n) μ ν).symm.comp
    (Measure.measurePreserving_swap.comp (MeasurePreserving.id _))

/-- A bounded causal real-valued test on one spatial slice yields
the archived squared response of the finite-sign projection. -/
theorem scalar_replay_slice_energy
    {B : Type*} [MeasurableSpace B] {μ : Measure B} [IsFiniteMeasure μ] {n : ℕ}
    (i : Fin n) (V : Signs n → B → ℝ → ℝ)
    (hMeas : ∀ e, Measurable (fun z : B × ℝ => V e z.1 z.2))
    (hL₂ : ∀ e, MemLp (fun z : B × ℝ => V e z.1 z.2) 2
      (μ.prod (volume.restrict (Icc (-3 : ℝ) 3))))
    (test : (Signs n × B) × ℝ → ℝ) (hTest : Measurable test)
    (hCausal : ∀ (e e' : Signs n), (∀ j : Fin n, j.val < i.val → e j = e' j) →
      ∀ z x, test ((e,z),x) = test ((e',z),x))
    {G : Set (Signs n × B)} (hG : MeasurableSet G)
    (hBound : ∀ z, |test z| ≤ 1) (hZero : ∀ z, z.1 ∉ G → test z = 0)
    {mass freq c C : ℝ} (hmass : 0 ≤ mass) (hfreq : 0 ≤ freq) (hc : 0 < c) (hC : 0 < C)
    (hSize : ((fairSigns n).prod μ).real G ≤ C*(mass*freq))
    (hPair : c*(mass*freq) ≤ ∫ p, (∫ x in Icc (-3 : ℝ) 3,
      test (p,x)*(V (forceSign p.1 i true) p.2 x - V (forceSign p.1 i false) p.2 x))
      ∂(fairSigns n).prod μ) :
    (c^2/(6*C))*(mass*freq) ≤ ∫ p,
      (branchDifference n i.val (fun e => V e p.1.2 p.2) p.1.1)^2
      ∂((fairSigns n).prod μ).prod (volume.restrict (Icc (-3 : ℝ) 3)) := by
  let ν := volume.restrict (Icc (-3 : ℝ) 3)
  let P := (fairSigns n).prod μ
  let raw (p : (Signs n × B) × ℝ) := V (forceSign p.1.1 i true) p.1.2 p.2 -
    V (forceSign p.1.1 i false) p.1.2 p.2
  let Δ (p : (Signs n × B) × ℝ) := branchDifference n i.val (fun e => V e p.1.2 p.2) p.1.1
  let X := B × ℝ
  let f (p : X × Signs n) := V p.2 p.1.1 p.1.2
  let e : (X × Signs n) ≃ᵐ (Signs n × B) × ℝ :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc.symm
  have hMP : MeasurePreserving e ((μ.prod ν).prod (fairSigns n)) (P.prod ν) :=
    measurePreserving_sign_spatial μ ν n
  have he (p : X × Signs n) : e p = ((p.2,p.1.1),p.1.2) := rfl
  let raw' := raw ∘ e
  let Δ' := Δ ∘ e
  have hΔMeas (s : Signs n) : StronglyMeasurable (fun z : X => Δ' (z,s)) := by
    simp only [Δ',Function.comp_apply,he,Δ,← projection_forceSign_difference i,
      signProjection_eq_mean_fill,signMean]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ (fun q _ =>
      (hMeas (forceSign (fillSuffix i.val s q) i true)).stronglyMeasurable.sub
        (hMeas (forceSign (fillSuffix i.val s q) i false)).stronglyMeasurable)).const_smul ((2 : ℝ)^n)⁻¹
  have hΔL₂ (s : Signs n) : MemLp (fun z : X => Δ' (z,s)) 2 (μ.prod ν) := by
    simp only [Δ',Function.comp_apply,he,Δ,← projection_forceSign_difference i,
      signProjection_eq_mean_fill,signMean]
    exact (memLp_finset_sum Finset.univ (fun q _ =>
      (hL₂ (forceSign (fillSuffix i.val s q) i true)).sub
        (hL₂ (forceSign (fillSuffix i.val s q) i false)))).const_smul ((2 : ℝ)^n)⁻¹
  have hDelta' : MemLp Δ' 2 ((μ.prod ν).prod (fairSigns n)) :=
    (memLp_two_iff_integrable_sq (finite_right_stronglyMeasurable hΔMeas).aestronglyMeasurable).2
      (finite_right_integrable (fun s => (hΔMeas s).pow 2) (fun s => (hΔL₂ s).integrable_sq))
  have hDelta : MemLp Δ 2 (P.prod ν) := by
    simpa only [Δ',Function.comp_def,e.apply_symm_apply] using hDelta'.comp_measurePreserving hMP.symm
  have hRaw' : MemLp raw' 2 ((μ.prod ν).prod (fairSigns n)) := by
    have hSm (s : Signs n) : StronglyMeasurable (fun z : X => raw' (z,s)) :=
      ((hMeas (forceSign s i true)).sub (hMeas (forceSign s i false))).stronglyMeasurable
    exact (memLp_two_iff_integrable_sq (finite_right_stronglyMeasurable hSm).aestronglyMeasurable).2
      (finite_right_integrable (fun s => (hSm s).pow 2) (fun s =>
        ((hL₂ (forceSign s i true)).sub (hL₂ (forceSign s i false))).integrable_sq))
  have hRaw : MemLp raw 2 (P.prod ν) := by
    simpa only [raw',Function.comp_def,e.apply_symm_apply] using hRaw'.comp_measurePreserving hMP.symm
  have hTestL₂ : MemLp test 2 (P.prod ν) :=
    MemLp.of_bound (p := 2) hTest.aestronglyMeasurable 1 (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hBound z)
  let test' := test ∘ e
  let T (p : X × Signs n) : ℝ →ₗ[ℝ] ℝ := test' p • LinearMap.id
  have hT (z : X) (s s' : Signs n) (hs : ∀ j : Fin n, j.val < i.val → s j = s' j) :
      T (z,s) = T (z,s') := by
    dsimp only [T,test',Function.comp_apply]
    rw [he,he,hCausal s s' hs z.1 z.2]
  have hPairRaw := hTestL₂.integrable_mul hRaw
  have hPairProj := hTestL₂.integrable_mul hDelta
  have hProjection := integrated_forced_difference_test i f T hT
    (hMP.integrable_comp_of_integrable hPairRaw) (hMP.integrable_comp_of_integrable hPairProj)
  have hProjEq : (∫ p, test p * Δ p ∂P.prod ν) = ∫ p, test p * raw p ∂P.prod ν := by
    have h1 (g : (Signs n × B) × ℝ → ℝ) (hg : Integrable g (P.prod ν)) :
        (∫ z, g z ∂P.prod ν) = ∫ z, g (e z) ∂(μ.prod ν).prod (fairSigns n) := by
      rw [← hMP.map_eq]
      exact integral_map hMP.measurable.aemeasurable (hMP.map_eq.symm ▸ hg.aestronglyMeasurable)
    exact (h1 _ hPairProj).trans (hProjection.trans (h1 _ hPairRaw).symm)
  apply slice_energy_lower_of_integrated_response hG hmass hfreq hc hC hSize hTestL₂ hDelta hBound hZero
  rw [hProjEq]
  have heq := integral_prod (fun p => test p * raw p) hPairRaw
  rw [heq]
  exact hPair

end SBM
