import SBM.FrozenShiftedScalarTest
import Mathlib.Probability.ConditionalProbability

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
/-- Integrability is preserved on a positive-probability conditioning
event. -/
theorem integrable_cond_initial_event {E : Set Ω} (hE : P E ≠ 0)
    {X : Ω → ℝ} (hX : Integrable X P) : Integrable X (P[|E]) :=
  hX.restrict.smul_measure (ENNReal.inv_ne_top.mpr hE)

/-- Conditioning on an event in the time-zero sigma-field preserves all
martingale identities on a filtration carrying that event at every time.
This applies both to increments and to compensated products. -/
theorem martingale_cond_initial_event {ι : Type} [Preorder ι]
    {F : Filtration ι mΩ} {E : Set Ω} (hE : P E ≠ 0)
    (hPast : ∀ t, MeasurableSet[F t] E)
    {M : ι → Ω → ℝ} (hM : Martingale M F P) :
    Martingale M F (P[|E]) := by
  haveI := cond_isProbabilityMeasure hE
  have hInt (t : ι) := integrable_cond_initial_event hE (hM.integrable t)
  refine ⟨hM.adapted, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hInt t)
    (fun _ _ _ => (hInt s).integrableOn) ?_ (hM.adapted s).aestronglyMeasurable
  intro D hD _
  have hDm := F.le s D hD
  have heq (r : ι) :
      (∫ ω in D, M r ω ∂P[|E]) = ((P E)⁻¹).toReal * ∫ ω in D ∩ E, M r ω ∂P := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
      Measure.restrict_restrict hDm]
  rw [heq s, heq t, hM.setIntegral_eq hst (hD.inter (hPast s))]

omit [IsFiniteMeasure P] in
/-- A bounded weight known throughout the filtration can multiply a
martingale. In particular this applies to a localized reciprocal
initial gap, and to its square for a bracket compensator. -/
theorem martingale_mul_initial_weight {ι : Type} [Preorder ι]
    {F : Filtration ι mΩ} {M : ι → Ω → ℝ}
    (hM : Martingale M F P) {c : Ω → ℝ} {D : ℝ}
    (hc : ∀ t, StronglyMeasurable[F t] c) (hD : ∀ ω, ‖c ω‖ ≤ D) :
    Martingale (fun t ω => c ω * M t ω) F P := by
  refine ⟨fun t => (hc t).mul (hM.adapted t), fun s t hst => ?_⟩
  have hi : Integrable (fun ω => c ω * M t ω) P :=
    (hM.integrable t).bdd_mul ((hc t).aestronglyMeasurable.mono (F.le t)) ⟨D, hD⟩
  refine (condExp_mul_of_stronglyMeasurable_left (hc s) hi (hM.integrable t)).trans ?_
  filter_upwards [hM.condExp_ae_eq hst] with ω hω
  change c ω * P[M t | F s] ω = c ω * M s ω
  rw [hω]

omit [IsFiniteMeasure P] in
/-- Conditioning on an initial event preserves product-space
integrability for the drift and bracket rates. -/
theorem integrable_cond_initial_event_prod {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {E : Set Ω} (hE : P E ≠ 0)
    {f : Ω × X → ℝ} (hf : Integrable f (P.prod ν)) :
    Integrable f ((P[|E]).prod ν) := by
  rw [ProbabilityTheory.cond, Measure.prod_smul_left]
  have hle : (P.restrict E).prod ν ≤ P.prod ν := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.prod_apply hs, Measure.prod_apply hs]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  exact (hf.mono_measure hle).smul_measure (ENNReal.inv_ne_top.mpr hE)

omit [IsFiniteMeasure P] in
/-- Bounded restriction to the initial event preserves all finite
integrand norms in the original time-space measure. -/
theorem memLp_cond_initial_event_prod {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {E : Set Ω} (hE : P E ≠ 0)
    {p : ℝ≥0∞} {f : Ω × X → ℝ} (hf : MemLp f p (P.prod ν)) :
    MemLp f p ((P[|E]).prod ν) := by
  rw [ProbabilityTheory.cond, Measure.prod_smul_left]
  have hle : (P.restrict E).prod ν ≤ P.prod ν := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.prod_apply hs, Measure.prod_apply hs]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  exact (hf.mono_measure hle).smul_measure (ENNReal.inv_ne_top.mpr hE)

/-- An event available at the left endpoint is available throughout the
frozen filtration, including in its constant extension before time zero. -/
theorem frozenSlab_initial_event {F : Filtration ℝ mΩ} {a T : ℝ} (hT : 0 ≤ T)
    {E : Set Ω} (hE : MeasurableSet[F a] E) (s : ℝ) :
    MeasurableSet[reindexFiltration F (frozenSlabTime a T) (monotone_frozenSlabTime a T) s] E :=
  F.mono (le_add_of_nonneg_right (le_min hT (le_max_left 0 s))) E hE

end SBM
