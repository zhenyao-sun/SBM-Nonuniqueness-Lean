import SBM.ChronologicalSourceDensity

open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

variable {Ω : Type} {Base : Type*} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} {μ : Measure Base}

/-- The finite joint experiment uses the product likelihood for each
fixed sign array, weighted by the fair-sign law. -/
noncomputable def chronologicalSignChoice (P : Measure Ω) {n : ℕ}
    (L : Signs n → Ω → ℝ) : Measure (Signs n × Ω) :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ • Measure.sum
    (fun s : Signs n => (Measure.dirac s).prod (likelihoodMeasure P (L s)))

/-- If every fixed-sign tilted law gives the same law for the shifted
base data, the signed experiment transports to the exact product law. -/
theorem chronologicalSignChoice_map_base {n : ℕ}
    (L : Signs n → Ω → ℝ) (Z : Signs n → Ω → Base) [SFinite μ]
    (hfin : ∀ s, IsFiniteMeasure (likelihoodMeasure P (L s)))
    (hZ : ∀ s, Measurable (Z s)) (hlaw : ∀ s, (likelihoodMeasure P (L s)).map (Z s) = μ) :
    (chronologicalSignChoice P L).map (fun p => (p.1, Z p.1 p.2)) = (fairSigns n).prod μ := by
  let f (p : Signs n × Ω) := (p.1, Z p.1 p.2)
  have hf₀ : Measurable (fun p : Signs n × Ω => Z p.1 p.2) :=
    measurable_from_prod_countable_right hZ
  have hf : Measurable f := measurable_fst.prodMk hf₀
  have hcount : Measure.sum (fun s : Signs n => Measure.dirac s) = Measure.count := by
    simpa only [Measure.count_singleton, one_smul] using
      (Measure.sum_smul_dirac (Measure.count : Measure (Signs n)))
  rw [chronologicalSignChoice, Measure.map_smul, Measure.map_sum hf.aemeasurable,
    fairSigns_eq_count, Measure.prod_smul_left, ← hcount, Measure.prod_sum_left]
  congr 1
  apply congrArg Measure.sum
  funext s
  letI := hfin s
  rw [Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left, ← hlaw s, Measure.dirac_prod,
    Measure.map_map measurable_prodMk_left (hZ s)]
  rfl

/-- The sample marginal of the signed experiment is unchanged when
the average density is one almost surely. -/
theorem chronologicalSignChoice_map_sample {n : ℕ} (L : Signs n → Ω → ℝ)
    (hL : ∀ s, Measurable (L s)) (hpos : ∀ s, ∀ᵐ ω ∂P, 0 ≤ L s ω)
    (hmean : ∀ᵐ ω ∂P, signMean (fun s => L s ω) = 1)
    [IsFiniteMeasure P] (hfin : ∀ s, IsFiniteMeasure (likelihoodMeasure P (L s))) :
    (chronologicalSignChoice P L).map Prod.snd = P := by
  have hmap (s : Signs n) :
      ((Measure.dirac s).prod (likelihoodMeasure P (L s))).map Prod.snd = likelihoodMeasure P (L s) := by
    letI := hfin s
    rw [Measure.dirac_prod, Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  rw [chronologicalSignChoice, Measure.map_smul, Measure.map_sum measurable_snd.aemeasurable]
  simp only [hmap]
  ext A hA
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hA, tsum_fintype]
  have hr : ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
  simp only [likelihoodMeasure, withDensity_apply _ hA, ← lintegral_finset_sum Finset.univ
    (fun s _ => (hL s).ennreal_ofReal), ← lintegral_const_mul' _ _ hr]
  rw [← setLIntegral_one (μ := P) A]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hpos : ∀ᵐ ω ∂P, ∀ s, 0 ≤ L s ω),
    ae_restrict_of_ae hmean] with ω hω hω'
  have hn : (0 : ℝ) ≤ (2 ^ n)⁻¹ := by positivity
  have hc : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [hc, ← ENNReal.ofReal_sum_of_nonneg (fun s _ => hω s), ← ENNReal.ofReal_mul hn]
  change ENNReal.ofReal (signMean (fun s => L s ω)) = 1
  simp only [hω', ENNReal.ofReal_one]

end SBM
