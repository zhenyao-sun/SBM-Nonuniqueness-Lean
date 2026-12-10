import SBM.ChronologicalReplayObservationLaw
import SBM.LikelihoodL2

open MeasureTheory Filter Set
open scoped ENNReal BigOperators
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

/-- Averaging all free signs with sign `i` fixed leaves exactly the
specified density factor at slot `i`. -/
theorem signMean_prod_sourceDensities_forceSign {n : ℕ} (D : Fin n → Bool → ℝ)
    (hD : ∀ j, D j true + D j false = 2) (i : Fin n) (b : Bool) :
    signMean (fun s : Signs n => ∏ j, D j (forceSign s i b j)) = D i b := by
  classical
  let A (j : Fin n) (v : Bool) := if j = i then 1 else D j v
  have hA (j : Fin n) : A j true + A j false = 2 := by
    by_cases hj : j = i <;> norm_num [A, hj, hD]
  have he (s : Signs n) : (∏ j, D j (forceSign s i b j)) = D i b * ∏ j, A j (s j) := by
    have hAt : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase _ _ hAt, ← Finset.mul_prod_erase _ (fun j => A j (s j)) hAt]
    simp only [forceSign, Function.update_self, A, if_pos rfl, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp only [hji, if_false, Function.update_of_ne hji]
  simp_rw [he]
  change signMean (fun s : Signs n => D i b • ∏ j, A j (s j)) = D i b
  rw [signMean_smul, signMean_prod_sourceDensities A hA, smul_eq_mul, mul_one]

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- With one sign fixed, the sample marginal of the chronological
experiment is exactly the reference law tilted by that one slot. -/
theorem chronologicalSignChoice_map_sample_forced {n : ℕ}
    (D : ℕ → Bool → Ω → ℝ)
    (hD : ∀ j b, Measurable (D j b))
    (hDb : ∀ j b, ∀ᵐ ω ∂P, D j b ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hSum : ∀ j, ∀ᵐ ω ∂P, D j true ω + D j false ω = 2)
    (i : Fin n) (b : Bool) :
    let L (e : Signs n) := chronologicalDensity (fun j => D j (extendSigns (forceSign e i b) j)) n
    (chronologicalSignChoice P L).map Prod.snd = likelihoodMeasure P (D i b) := by
  intro L
  have hL (e : Signs n) : Measurable (L e) := Finset.measurable_prod _ fun j _ => hD j _
  have hB (e : Signs n) : ∀ᵐ ω ∂P, L e ω ∈ Icc ((1 / 2) ^ n) ((3 / 2) ^ n) :=
    chronologicalDensity_mem_Icc _ (fun j => hDb j _) n
  have hMean : ∀ᵐ ω ∂P, signMean (fun e => L e ω) = D i b ω := by
    filter_upwards [ae_all_iff.mpr hSum] with ω hω
    have he (e : Signs n) : L e ω = ∏ j : Fin n, D j (forceSign e i b j) ω := by
      unfold L chronologicalDensity
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro j _
      simp only [extendSigns, dif_pos j.isLt, Fin.eta]
    simp_rw [he]
    exact signMean_prod_sourceDensities_forceSign (fun j v => D j v ω) (fun j => hω j) i b
  have hfin (s : Signs n) : IsFiniteMeasure (likelihoodMeasure P (L s)) := by
    have h := likelihoodMeasure_le_smul ((hB s).mono fun _ h => h.2)
    refine ⟨(h univ).trans_lt ?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.ofReal_lt_top]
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
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hB), ae_restrict_of_ae hMean] with ω hω hω'
  have hn : (0 : ℝ) ≤ (2 ^ n)⁻¹ := by positivity
  have hc : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [hc, ← ENNReal.ofReal_sum_of_nonneg (fun s _ => le_trans (by positivity) (hω s).1),
    ← ENNReal.ofReal_mul hn]
  exact congrArg ENNReal.ofReal hω'

/-- Any measurable scalar observable that agrees under fixed-sign
replay transport has the exact single-slot tilted law when that sign
is forced and all remaining signs are averaged. -/
theorem forced_sign_replay_observation_law {n : ℕ}
    {μ : Measure Base} [SFinite μ] (D : ℕ → Bool → Ω → ℝ)
    (hD : ∀ j b, Measurable (D j b))
    (hDb : ∀ j b, ∀ᵐ ω ∂P, D j b ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hSum : ∀ j, ∀ᵐ ω ∂P, D j true ω + D j false ω = 2)
    (base : Signs n → Ω → Base)
    (hBase : ∀ e, MeasurePreserving (base e)
      (likelihoodMeasure P (chronologicalDensity (fun j => D j (extendSigns e j)) n)) μ)
    (read : Signs n × Base → ℝ) (hRead : Measurable read)
    (original : Ω → ℝ) (hOriginal : Measurable original)
    (i : Fin n) (b : Bool)
    (hMatch : ∀ e, e i = b → (fun ω => read (e, base e ω)) =ᵐ[
      likelihoodMeasure P (chronologicalDensity (fun j => D j (extendSigns e j)) n)] original) :
    ((fairSigns n).prod μ).map (fun z => read (forceSign z.1 i b, z.2)) =
      (likelihoodMeasure P (D i b)).map original := by
  let mutate (e : Signs n) := forceSign e i b
  let L (e : Signs n) := chronologicalDensity (fun j => D j (extendSigns (mutate e) j)) n
  have hfin (e : Signs n) : IsFiniteMeasure (likelihoodMeasure P (L e)) := by
    have h := likelihoodMeasure_le_smul
      ((chronologicalDensity_mem_Icc (fun j => D j (extendSigns (mutate e) j))
        (fun j => hDb j _) n).mono fun _ h => h.2)
    refine ⟨(h univ).trans_lt ?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.ofReal_lt_top]
  have hM : (chronologicalSignChoice P L).map Prod.snd = likelihoodMeasure P (D i b) :=
    chronologicalSignChoice_map_sample_forced D hD hDb hSum i b
  let g (z : Signs n × Base) := read (mutate z.1, z.2)
  let f (z : Signs n × Ω) := (z.1, base (mutate z.1) z.2)
  have hfm : Measurable f :=
    measurable_fst.prodMk (measurable_from_prod_countable_right fun e => (hBase (mutate e)).measurable)
  have hgm : Measurable g := hRead.comp
    (((measurable_of_countable mutate).comp measurable_fst).prodMk measurable_snd)
  have hMap : (chronologicalSignChoice P L).map f = (fairSigns n).prod μ :=
    chronologicalSignChoice_map_base L (base ∘ mutate) hfin
      (fun e => (hBase (mutate e)).measurable) (fun e => (hBase (mutate e)).map_eq)
  have hObs : g ∘ f =ᵐ[chronologicalSignChoice P L] original ∘ Prod.snd :=
    chronologicalSignChoice_ae_of_fixedSign L hfin
      (fun e ω => g (e, base (mutate e) ω) = original ω)
      (measurableSet_eq_fun (hgm.comp hfm) (hOriginal.comp measurable_snd))
      (fun e => hMatch (mutate e) (by simp [mutate, forceSign]))
  change ((fairSigns n).prod μ).map g = _
  rw [← hMap, Measure.map_map hgm hfm, Measure.map_congr hObs,
    ← Measure.map_map hOriginal measurable_snd, hM]

end SBM
