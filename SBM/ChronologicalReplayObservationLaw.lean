import SBM.ChronologicalSignLaw

open MeasureTheory Filter Set Function
open SBM.SelectionSignLaw SBM.SelectionSignProjection

namespace SBM

variable {Ω Base Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Base] [MeasurableSpace Ξ]
variable {P : Measure Ω} {μ : Measure Base} [SFinite μ]

/-- An almost-sure identity on each fixed-sign tilted space holds in
the joint fair-sign experiment. -/
theorem chronologicalSignChoice_ae_of_fixedSign {n : ℕ} (L : Signs n → Ω → ℝ)
    (hfin : ∀ s, IsFiniteMeasure (likelihoodMeasure P (L s))) (C : Signs n → Ω → Prop)
    (hCm : MeasurableSet {z : Signs n × Ω | C z.1 z.2})
    (hC : ∀ s, ∀ᵐ ω ∂likelihoodMeasure P (L s), C s ω) :
    ∀ᵐ z ∂chronologicalSignChoice P L, C z.1 z.2 := by
  have he (s : Signs n) : ∀ᵐ z ∂(Measure.dirac s).prod (likelihoodMeasure P (L s)), C z.1 z.2 := by
    letI := hfin s
    rw [Measure.dirac_prod]
    have hm : Measurable (fun ω : Ω => (s, ω)) := measurable_prodMk_left
    exact (ae_map_iff hm.aemeasurable hCm).mpr (hC s)
  rw [chronologicalSignChoice]
  exact ((Measure.ae_sum_iff).mpr he).filter_mono (Measure.ae_smul_measure_le _)

/-- Transport measurable replay observations from the canonical
fixed-sign branches to the original reference field. -/
theorem chronologicalSignChoice_replay_observation_law
    [AddGroup Ξ] [MeasurableSingletonClass Ξ] [MeasurableSub₂ Ξ] {n : ℕ} (L : Signs n → Ω → ℝ)
    (hfin : ∀ s, IsFiniteMeasure (likelihoodMeasure P (L s)))
    (base : Signs n → Ω → Base) (hBase : ∀ s, MeasurePreserving (base s) (likelihoodMeasure P (L s)) μ)
    (read : Signs n × Base → Ξ) (hRead : Measurable read)
    (original : Ω → Ξ) (hOriginal : Measurable original)
    (hMarginal : (chronologicalSignChoice P L).map Prod.snd = P)
    (hMatch : ∀ s, (fun ω => read (s, base s ω)) =ᵐ[likelihoodMeasure P (L s)] original) :
    ((fairSigns n).prod μ).map read = P.map original := by
  let f (z : Signs n × Ω) := (z.1, base z.1 z.2)
  let Q := chronologicalSignChoice P L
  have he : Q.map f = (fairSigns n).prod μ :=
    chronologicalSignChoice_map_base L base hfin (fun s => (hBase s).measurable) (fun s => (hBase s).map_eq)
  have hm : Measurable f :=
    measurable_fst.prodMk (measurable_from_prod_countable_right fun s => (hBase s).measurable)
  have hEq : read ∘ f =ᵐ[Q] original ∘ Prod.snd :=
    chronologicalSignChoice_ae_of_fixedSign L hfin (fun s ω => read (s, base s ω) = original ω)
      (measurableSet_eq_fun (hRead.comp hm) (hOriginal.comp measurable_snd)) hMatch
  calc
    _ = (Q.map f).map read := congrArg (Measure.map read) he.symm
    _ = Q.map (read ∘ f) := Measure.map_map hRead hm
    _ = Q.map (original ∘ Prod.snd) := Measure.map_congr hEq
    _ = (Q.map Prod.snd).map original := (Measure.map_map hOriginal measurable_snd).symm
    _ = _ := congrArg (Measure.map original) hMarginal

end SBM
