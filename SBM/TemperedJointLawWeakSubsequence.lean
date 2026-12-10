import SBM.CompactProbabilityMeasureWeak
import SBM.TemperedJointLawTightness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.UnitInterval

/-!
# Weak subsequences of tight joint path laws

Embed the path space into the countable cube by truncated distances to a
dense sequence. In the cube, compactness gives a weak limit. Tightness
forces the limit measure to have full mass on the embedded space.
-/

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace SBM

private abbrev WeakLawCube := ℕ → unitInterval

private theorem exists_embedding_weakLawCube (X : Type*) [MetricSpace X]
    [SeparableSpace X] [Nonempty X] :
    ∃ e : X → WeakLawCube, IsEmbedding e := by
  let d := TopologicalSpace.denseSeq X
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
  let e : X → WeakLawCube := fun x i ↦
    ⟨min (dist x (d i)) 1, le_min dist_nonneg zero_le_one, min_le_right _ _⟩
  have hproj (i : ℕ) : Continuous fun z : WeakLawCube ↦ (z i : ℝ) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hc : Continuous e :=
    continuous_pi fun i ↦ ((continuous_id.dist continuous_const).min continuous_const).subtype_mk _
  have hi : IsInducing e := isInducing_iff_nhds.mpr fun x ↦ by
    refine le_antisymm (Filter.tendsto_iff_comap.mp hc.continuousAt) ?_
    refine Metric.nhds_basis_ball.ge_iff.mpr ?_
    intro ε hε
    let δ := min (ε / 3) (1 / 3)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδε : δ ≤ ε / 3 := min_le_left _ _
    have hδone : δ ≤ 1 / 3 := min_le_right _ _
    obtain ⟨i, hxi⟩ := hd.exists_dist_lt x hδ
    let V : Set WeakLawCube := {z | (z i : ℝ) < 2 * δ}
    have hxV : e x ∈ V := by
      change min (dist x (d i)) 1 < 2 * δ
      exact (min_le_left _ _).trans_lt (by linarith [hxi, hδ])
    have hV : V ∈ 𝓝 (e x) :=
      (isOpen_lt (hproj i) continuous_const).mem_nhds hxV
    refine mem_comap.mpr ⟨V, hV, fun y hy ↦ ?_⟩
    change min (dist y (d i)) 1 < 2 * δ at hy
    have hyi := (min_lt_iff.mp hy).resolve_right (by linarith)
    exact Metric.mem_ball.mpr ((dist_triangle_right y x (d i)).trans_lt (by linarith))
  exact ⟨e, hi, hi.injective⟩

private theorem full_mass_range_of_tight_limit
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {e : X → Y} (hc : Continuous e) (he : MeasurableEmbedding e)
    {P : ℕ → ProbabilityMeasure X}
    (ht : IsTightMeasureSet (range fun n ↦ (P n : Measure X)))
    {Q : ProbabilityMeasure Y}
    (hQ : Tendsto (fun n ↦ (P n).map he.measurable.aemeasurable) atTop (𝓝 Q)) :
    (Q : Measure Y) (range e) = 1 := by
  apply le_antisymm prob_le_one
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have heε : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
  obtain ⟨K, hK, htK⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε heε
  have hclosed : IsClosed (e '' K) := (hK.image hc).isClosed
  have hlower (n : ℕ) : 1 - (ε : ℝ≥0∞) ≤ ((P n).map he.measurable.aemeasurable : Measure Y) (e '' K) := by
    rw [ProbabilityMeasure.toMeasure_map, he.map_apply, he.injective.preimage_image,
      tsub_le_iff_right]
    have htKn := htK (P n) (mem_range_self n)
    have hm : MeasurableSet K := by
      rw [← he.injective.preimage_image K]
      exact he.measurable hclosed.measurableSet
    calc
      1 = (P n : Measure X) K + (P n : Measure X) Kᶜ := by
        rw [measure_add_measure_compl hm, measure_univ]
      _ ≤ _ := add_le_add_left htKn _
  have hlower' : 1 - (ε : ℝ≥0∞) ≤ (Q : Measure Y) (e '' K) :=
    (le_limsup_of_frequently_le (Eventually.of_forall hlower).frequently).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hclosed)
  exact tsub_le_iff_right.mp (hlower'.trans (measure_mono (image_subset_range e K)))

private theorem tendsTo_of_map_tendsTo
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {e : X → Y} (hi : IsInducing e) (he : MeasurableEmbedding e)
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure Y}
    (hQ : Tendsto (fun k ↦ (P k).map he.measurable.aemeasurable) atTop (𝓝 Q))
    (hfull : (Q : Measure Y) (range e) = 1) :
    ∃ μ : ProbabilityMeasure X, Tendsto P atTop (𝓝 μ) := by
  let ρ := (Q : Measure Y).comap e
  have hρ : ρ univ = 1 := by
    rw [he.comap_apply, image_univ, hfull]
  let μ : ProbabilityMeasure X := ⟨ρ, ⟨hρ⟩⟩
  have hmap : ρ.map e = Q := by
    rw [he.map_comap]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    change (Q : Measure Y) (range e)ᶜ = 0
    rw [measure_compl he.measurableSet_range (measure_ne_top _ _), measure_univ, hfull]
    simp
  refine ⟨μ, tendsto_of_forall_isOpen_le_liminf_nat fun G hG ↦ ?_⟩
  obtain ⟨V, hV, rfl⟩ := hi.isOpen_iff.mp hG
  have happly : (μ : Measure X) (e ⁻¹' V) = (Q : Measure Y) V := by
    change ρ (e ⁻¹' V) = _
    rw [← he.map_apply, hmap]
  have hseq (k : ℕ) :
      (((P k).map he.measurable.aemeasurable : ProbabilityMeasure Y) : Measure Y) V =
        (P k : Measure X) (e ⁻¹' V) := by rw [ProbabilityMeasure.toMeasure_map, he.map_apply]
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hV
  rw [← happly] at hl
  simp_rw [hseq] at hl
  apply ENNReal.coe_le_coe.mp
  have hcoe : ((atTop.liminf (fun k ↦ P k (e ⁻¹' V)) : ℝ≥0) : ℝ≥0∞) =
      atTop.liminf (fun k ↦ (P k : Measure X) (e ⁻¹' V)) := by
    simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact Monotone.map_liminf_of_continuousAt ENNReal.coe_mono _ ENNReal.continuous_coe.continuousAt
      (IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩) ⟨0, by simp⟩
  rw [hcoe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact hl

/-- A tight sequence of probability measures on a Polish Borel space has a
weakly convergent subsequence. -/
theorem exists_weak_subsequence_of_tight {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : ℕ → ProbabilityMeasure X)
    (ht : IsTightMeasureSet (range fun n ↦ (P n : Measure X))) :
    ∃ (μ : ProbabilityMeasure X) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (P ∘ σ) atTop (𝓝 μ) := by
  letI : Nonempty X := (P 0).nonempty
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable X
  letI : MeasurableSpace WeakLawCube := borel WeakLawCube
  letI : BorelSpace WeakLawCube := ⟨rfl⟩
  letI : CompactSpace (ProbabilityMeasure WeakLawCube) := compactSpace_probabilityMeasure_of_compactSpace
  obtain ⟨e, he⟩ := exists_embedding_weakLawCube X
  have heM := he.continuous.measurable.measurableEmbedding he.injective
  let P' : ℕ → ProbabilityMeasure WeakLawCube := fun n ↦ (P n).map heM.measurable.aemeasurable
  obtain ⟨Q, σ, hσ, hQ⟩ := CompactSpace.tendsto_subseq P'
  have hT : IsTightMeasureSet (range fun n ↦ ((P ∘ σ) n : Measure X)) :=
    ht.subset (range_comp_subset_range σ (fun n ↦ (P n : Measure X)))
  have hfull := full_mass_range_of_tight_limit he.continuous heM hT hQ
  obtain ⟨μ, hμ⟩ := tendsTo_of_map_tendsTo he.isInducing heM hQ hfull
  exact ⟨μ, σ, hσ, hμ⟩

/-- Weak subsequence extraction for the archived joint law of the fields and coordinates. -/
theorem exists_temperedJointLaw_weak_subsequence
    [MeasurableSpace TemperedJointLawSpace] [BorelSpace TemperedJointLawSpace]
    (P : ℕ → ProbabilityMeasure TemperedJointLawSpace)
    (ht : IsTightMeasureSet (range fun n ↦ (P n : Measure TemperedJointLawSpace))) :
    ∃ (μ : ProbabilityMeasure TemperedJointLawSpace) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (P ∘ σ) atTop (𝓝 μ) :=
  letI := polishSpace_temperedJointLawSpace
  exists_weak_subsequence_of_tight P ht

/-- The two tight field marginals and one fixed coordinate law give a weak
subsequence of the original joint laws. -/
theorem exists_temperedJointLaw_weak_subsequence_of_fixedNoise
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    [MeasurableSpace BrownianCoordinatePathSpace] [BorelSpace BrownianCoordinatePathSpace]
    (P : ℕ → ProbabilityMeasure TemperedJointLawSpace)
    (noise : Measure BrownianCoordinatePathSpace) [IsFiniteMeasure noise]
    (h₁ : IsTightMeasureSet (range fun n ↦ Measure.map Prod.fst (P n : Measure TemperedJointLawSpace)))
    (h₂ : IsTightMeasureSet (range fun n ↦
      Measure.map (fun p : TemperedJointLawSpace ↦ p.2.1) (P n : Measure TemperedJointLawSpace)))
    (hn : ∀ n : ℕ, Measure.map (fun p : TemperedJointLawSpace ↦ p.2.2)
      (P n : Measure TemperedJointLawSpace) = noise) :
    ∃ (μ : ProbabilityMeasure TemperedJointLawSpace) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (P ∘ σ) atTop (𝓝 μ) := by
  apply exists_temperedJointLaw_weak_subsequence P
  apply isTightMeasureSet_temperedJointLaw_of_fixedNoise noise
  · simpa only [← range_comp, Function.comp_def] using h₁
  · simpa only [← range_comp, Function.comp_def] using h₂
  · rintro _ ⟨n, rfl⟩
    exact hn n

end SBM
