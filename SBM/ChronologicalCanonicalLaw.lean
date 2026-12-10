import SBM.TerminalSpatialWhiteNoise
import SBM.ChronologicalSignLaw
import SBM.CanonicalNoiseRealization

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

variable {Ω Seed : Type} [MeasurableSpace Ω] [MeasurableSpace Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- The full chronological likelihood leaves the initial seed law fixed. -/
theorem chronologicalLikelihood_map_seed
    (clock : ℕ → ℝ) (hc : Monotone clock) (hc₀ : clock 0 = 0)
    (D : ℕ → Ω → ℝ) (hD : ∀ i, Measurable[F.filtration (clock (i + 1))] (D i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, D i ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hmean : ∀ i, P[D i | F.filtration (clock i)] =ᵐ[P] 1)
    (n : ℕ) {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed) :
    (likelihoodMeasure P (chronologicalDensity D n)).map seed = P.map seed := by
  have hm : Measurable seed := hseed.mono (F.filtration.le _) le_rfl
  ext A hA
  rw [Measure.map_apply hm hA, Measure.map_apply hm hA]
  have h := chronologicalLikelihood_apply_past F.filtration clock hc D hD hbound hmean
    (Nat.zero_le n) (by simpa only [hc₀] using hseed hA)
  simpa [likelihoodMeasure, chronologicalDensity] using h

set_option maxHeartbeats 850000 in
/-- The selected-sign experiment has the original reference sample
marginal, and its shifted white-noise record, initial seed and full
sign array have the exact product law. The local likelihood factors
for both signs are evaluated on the same reference sample. -/
theorem WhiteNoise.exists_chronological_signs_baseLaw (W : WhiteNoise F)
    (clock : ℕ → ℝ) (hc : Monotone clock) (hc₀ : clock 0 = 0) (n : ℕ)
    (D : ℕ → Bool → Ω → ℝ) (k : ℕ → Bool → PredictableL2 F)
    (hD : ∀ i e, Measurable[F.filtration (clock (i + 1))] (D i e))
    (hbound : ∀ i e, ∀ᵐ ω ∂P, D i e ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hmean : ∀ i e, P[D i e | F.filtration (clock i)] =ᵐ[P] 1)
    (hcancel : ∀ i < n, ∀ᵐ ω ∂P, D i true ω + D i false ω = 2)
    (hsupp : ∀ i < n, ∀ e z, z.2.1 ∉ Ioc (clock i) (clock (i + 1)) → (k i e).val z = 0)
    (hlocal : ∀ i < n, ∀ e, ∃ C ≥ 0, (∀ᵐ ω ∂P, (∫ p, (k i e).val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2) ∧
      ∃ W' : WhiteNoise (F.ofLikelihood ((hD i e).mono (F.filtration.le _) le_rfl)
        ((hbound i e).mono fun _ h => (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1)),
        ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue (k i e) r.predictableIndicator)
    {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed) :
    let L (e : Signs n) := chronologicalDensity (fun j => D j (extendSigns e j)) n
    ∃ (hLm : ∀ e, Measurable (L e)) (hLp : ∀ e, ∀ᵐ ω ∂P, 0 < L e ω)
      (W' : ∀ e : Signs n, WhiteNoise (F.ofLikelihood (hLm e) (hLp e))),
      (∀ e r, (W' e).value r =ᵐ[P] W.shiftedWalshValue
        (PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) (fun i => k i (extendSigns e i)))
        r.predictableIndicator) ∧
      (chronologicalSignChoice P L).map Prod.snd = P ∧
      (chronologicalSignChoice P L).map (fun p => (p.1, seed p.2, (W' p.1).canonicalSample p.2)) =
        (fairSigns n).prod ((P.map seed).prod gaussianNoiseMeasure) := by
  classical
  intro L
  have hex (e : Signs n) := W.exists_chronological_shiftedWhiteNoise clock hc hc₀
    (fun i => D i (extendSigns e i)) (fun i => hD i _) (fun i => hbound i _) (fun i => hmean i _)
    (fun i => k i (extendSigns e i)) n (fun i hi z hz => hsupp i hi _ z hz)
    (fun i hi => hlocal i hi _)
  choose hLm hLp W' hW' using hex
  have hQ (e : Signs n) : IsProbabilityMeasure (likelihoodMeasure P (L e)) := by
    apply likelihoodMeasure_isProbability
    · exact chronologicalDensity_integrable (fun i => D i (extendSigns e i))
        (fun i => (hD i _).mono (F.filtration.le _) le_rfl) (fun i => hbound i _) n
    · exact (hLp e).mono fun _ h => h.le
    · exact chronologicalDensity_integral_eq_one F.filtration clock hc
        (fun i => D i (extendSigns e i)) (fun i => hD i _) (fun i => hbound i _) (fun i => hmean i _) n
  have hfin (e : Signs n) : IsFiniteMeasure (likelihoodMeasure P (L e)) := by
    letI := hQ e
    infer_instance
  have hcan : ∀ᵐ ω ∂P, ∀ i : Fin n, D i true ω + D i false ω = 2 :=
    ae_all_iff.mpr fun i => hcancel i i.isLt
  have htotal : ∀ᵐ ω ∂P, signMean (fun e => L e ω) = 1 := by
    filter_upwards [hcan] with ω hω
    have he (e : Signs n) : L e ω = ∏ i : Fin n, D i (e i) ω := by
      change (∏ j ∈ Finset.range n, D j (extendSigns e j) ω) = _
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro i _
      simp [extendSigns, i.isLt]
    simpa only [he] using signMean_prod_sourceDensities (fun i e => D i e ω) hω
  refine ⟨hLm, hLp, W', hW',
    chronologicalSignChoice_map_sample L hLm (fun e => (hLp e).mono fun _ h => h.le) htotal hfin, ?_⟩
  refine chronologicalSignChoice_map_base L (fun e ω => (seed ω, (W' e).canonicalSample ω)) hfin ?_ ?_
  · intro e
    letI := hQ e
    have hm : Measurable seed := hseed.mono (F.filtration.le _) le_rfl
    exact hm.prodMk (W' e).measurePreserving_canonicalSample.measurable
  · intro e
    letI := hQ e
    rw [(W' e).map_seed_canonicalSample hseed,
      chronologicalLikelihood_map_seed clock hc hc₀ (fun i => D i (extendSigns e i))
        (fun i => hD i _) (fun i => hbound i _) (fun i => hmean i _) n hseed]

end SBM
