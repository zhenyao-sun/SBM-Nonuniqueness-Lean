import SBM.SelectionSampler
import SBM.SelectionPairDensity

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace SBM.SelectionSampler

open SBM.SelectionLimit SBM.SelectionPacking

private theorem clip_nonneg (a : ℝ) : 0 ≤ clip a := le_max_left _ _
private theorem clip_le_one (a : ℝ) : clip a ≤ 1 := max_le zero_le_one (min_le_right _ _)
private theorem continuous_clip : Continuous clip := continuous_const.max (continuous_id.min continuous_const)

/-- Read the archived proposal density directly from a spatial row.
Using measurable rows gives the same sampler without requiring a
continuous version to define the finite regularized experiment. -/
noncomputable def rowBaseDensity (q ell : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  q ^ (2 * ell) * max (v x) 0 * Real.exp (-q * max (v x) 0)

noncomputable def rowLocalMass (m : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (x - Real.sqrt m) (x + Real.sqrt m), max (v y) 0

noncomputable def rowGaussianAverage (b h : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * ∫ y, Real.exp (-b * (y - x) ^ 2 / h) * max (v y) 0

noncomputable def rowScreen (N : ℕ) (m b c₀ C₀ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  clip (rowLocalMass m v x / (c₀ * m) - 1) *
    clip (2 - 2 * rowGaussianAverage b m v x / C₀) *
    ∏ k ∈ Finset.range (N + 1),
      clip (2 - 2 * (∑ j ∈ Finset.range (k + 1), rowGaussianAverage b (dyadicRadius j) v x) /
        (C₀ * ((k : ℝ) + 1)))

noncomputable def rowProposalDensity (N : ℕ) (m b c₀ C₀ q ell : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  screenedProposalDensity (rowBaseDensity q ell v) (rowScreen N m b c₀ C₀ v) x

theorem rowProposalDensity_eq_profile (N : ℕ) (m b c₀ C₀ q ell : ℝ)
    (w : WeightedProfile) : rowProposalDensity N m b c₀ C₀ q ell (fieldValue w) =
      proposalDensity N m b c₀ C₀ q ell w := by
  funext x
  unfold rowProposalDensity proposalDensity screenedProposalDensity
  have h (x : ℝ) : max (fieldValue w x) 0 = fieldValue w x := max_eq_left (fieldValue_nonneg w x)
  simp only [rowBaseDensity, rowScreen, rowLocalMass, rowGaussianAverage, baseDensity,
    screenCutoff, localMass, gaussianAverage, h]

theorem rowBaseDensity_bounds {q : ℝ} (hq : 0 < q) (ell : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    0 ≤ rowBaseDensity q ell v x ∧ rowBaseDensity q ell v x ≤ q ^ (2 * ell) / q := by
  let a := max (v x) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hqell := Real.rpow_nonneg hq.le (2 * ell)
  refine ⟨mul_nonneg (mul_nonneg hqell ha) (Real.exp_pos _).le, ?_⟩
  have he : (q * a) * Real.exp (-(q * a)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (q * a)]
  rw [le_div_iff₀ hq]
  calc
    _ = q ^ (2 * ell) * ((q * a) * Real.exp (-(q * a))) := by
      change q ^ (2 * ell) * a * Real.exp (-q * a) * q = _
      rw [neg_mul]
      ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hqell

theorem rowScreen_bounds (N : ℕ) (m b c₀ C₀ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    0 ≤ rowScreen N m b c₀ C₀ v x ∧ rowScreen N m b c₀ C₀ v x ≤ 1 := by
  unfold rowScreen
  refine ⟨mul_nonneg (mul_nonneg (clip_nonneg _) (clip_nonneg _))
    (Finset.prod_nonneg fun _ _ => clip_nonneg _), ?_⟩
  refine mul_le_one₀ (mul_le_one₀ (clip_le_one _) (clip_nonneg _) (clip_le_one _))
    (Finset.prod_nonneg fun _ _ => clip_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => clip_nonneg _) (fun _ _ => clip_le_one _)

variable {Ω : Type*} [MeasurableSpace Ω] {v : Ω → ℝ → ℝ}

theorem measurable_rowBaseDensity (q ell : ℝ) (hv : Measurable (Function.uncurry v)) :
    Measurable (fun z : Ω × ℝ => rowBaseDensity q ell (v z.1) z.2) := by
  let u (z : Ω × ℝ) := max (v z.1 z.2) 0
  have hm : Measurable u := hv.max measurable_const
  exact (hm.const_mul _).mul (Real.measurable_exp.comp (hm.const_mul (-q)))

theorem measurable_rowLocalMass (m : ℝ) (hv : Measurable (Function.uncurry v)) :
    Measurable (fun z : Ω × ℝ => rowLocalMass m (v z.1) z.2) := by
  let f (z : (Ω × ℝ) × ℝ) := max (v z.1.1 z.2) 0
  have hf : Measurable f := (hv.comp (measurable_fst.fst.prodMk measurable_snd)).max measurable_const
  let A := {z : (Ω × ℝ) × ℝ | z.2 ∈ Icc (z.1.2 - Real.sqrt m) (z.1.2 + Real.sqrt m)}
  have hA : MeasurableSet A := (measurableSet_le (measurable_fst.snd.sub_const _) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.snd.add_const _))
  have he (z : Ω × ℝ) : rowLocalMass m (v z.1) z.2 = ∫ y, A.indicator f (z, y) := by
    rw [rowLocalMass, ← integral_indicator measurableSet_Icc]
    rfl
  simp_rw [he]
  exact ((hf.indicator hA).stronglyMeasurable.integral_prod_right').measurable

theorem measurable_rowGaussianAverage (b h : ℝ) (hv : Measurable (Function.uncurry v)) :
    Measurable (fun z : Ω × ℝ => rowGaussianAverage b h (v z.1) z.2) := by
  have hβ : Measurable (fun z : (Ω × ℝ) × ℝ => Real.exp (-b * (z.2 - z.1.2) ^ 2 / h)) := by
    fun_prop
  have hV : Measurable (fun z : (Ω × ℝ) × ℝ => max (v z.1.1 z.2) 0) :=
    (hv.comp (measurable_fst.fst.prodMk measurable_snd)).max measurable_const
  exact (((hβ.mul hV).stronglyMeasurable.integral_prod_right').measurable).const_mul _

theorem measurable_rowScreen (N : ℕ) (m b c₀ C₀ : ℝ) (hv : Measurable (Function.uncurry v)) :
    Measurable (fun z : Ω × ℝ => rowScreen N m b c₀ C₀ (v z.1) z.2) := by
  unfold rowScreen
  refine ((continuous_clip.measurable.comp
      (((measurable_rowLocalMass m hv).div_const _).sub_const _)).mul
    (continuous_clip.measurable.comp (measurable_const.sub
      (((measurable_rowGaussianAverage b m hv).const_mul _).div_const _)))).mul ?_
  exact Finset.measurable_prod _ fun k _ => continuous_clip.measurable.comp
    (measurable_const.sub (((Finset.measurable_sum _ fun j _ =>
      measurable_rowGaussianAverage b (dyadicRadius j) hv).const_mul _).div_const _))

theorem measurable_rowProposalDensity (N : ℕ) (m b c₀ C₀ q ell : ℝ)
    (hv : Measurable (Function.uncurry v)) :
    Measurable (fun z : Ω × ℝ => rowProposalDensity N m b c₀ C₀ q ell (v z.1) z.2) := by
  have hB := measurable_rowBaseDensity q ell hv
  have hJ : Measurable (fun ω => ∫ x in Icc (-1 : ℝ) 1, rowBaseDensity q ell (v ω) x) :=
    (hB.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc (-1 : ℝ) 1))).measurable
  exact (hB.div (measurable_const.add (hJ.comp measurable_fst))).mul
    (measurable_rowScreen N m b c₀ C₀ hv)

/-- Altering a spatial row on a Lebesgue-null set does not affect the
mass assigned by the proposal sampler. -/
theorem rowProposalDensity_congr_ae (N : ℕ) (m b c₀ C₀ q ell : ℝ)
    {u v : ℝ → ℝ} (h : u =ᵐ[volume] v) :
    rowProposalDensity N m b c₀ C₀ q ell u =ᵐ[volume] rowProposalDensity N m b c₀ C₀ q ell v := by
  have hBase : rowBaseDensity q ell u =ᵐ[volume] rowBaseDensity q ell v :=
    h.mono fun _ he => by simp only [rowBaseDensity, he]
  have hMass (x : ℝ) : rowLocalMass m u x = rowLocalMass m v x := by
    apply integral_congr_ae
    exact ae_restrict_of_ae (h.mono fun _ he => congrArg (fun z : ℝ => max z 0) he)
  have hGaussian (a x : ℝ) : rowGaussianAverage b a u x = rowGaussianAverage b a v x := by
    unfold rowGaussianAverage
    congr 1
    apply integral_congr_ae
    exact h.mono fun y he => congrArg (fun z : ℝ => Real.exp (-b * (y - x) ^ 2 / a) * max z 0) he
  have hScreen (x : ℝ) : rowScreen N m b c₀ C₀ u x = rowScreen N m b c₀ C₀ v x := by
    simp only [rowScreen, hMass, hGaussian]
  have hJ : (∫ x in Icc (-1 : ℝ) 1, rowBaseDensity q ell u x) =
      ∫ x in Icc (-1 : ℝ) 1, rowBaseDensity q ell v x :=
    integral_congr_ae (ae_restrict_of_ae hBase)
  filter_upwards [hBase] with x hx
  simp only [rowProposalDensity, screenedProposalDensity, hx, hJ, hScreen]

private theorem measurable_rowBaseDensity_fixed (q ell : ℝ) {v : ℝ → ℝ} (hv : Measurable v) :
    Measurable (rowBaseDensity q ell v) := by
  have hv' : Measurable (Function.uncurry (fun _ : Unit => v)) := hv.comp measurable_snd
  have hs : Measurable (fun x : ℝ => (((), x) : Unit × ℝ)) := measurable_const.prodMk measurable_id
  exact (measurable_rowBaseDensity q ell hv').comp hs

private theorem measurable_rowScreen_fixed (N : ℕ) (m b c₀ C₀ : ℝ) {v : ℝ → ℝ} (hv : Measurable v) :
    Measurable (rowScreen N m b c₀ C₀ v) := by
  have hv' : Measurable (Function.uncurry (fun _ : Unit => v)) := hv.comp measurable_snd
  have hs : Measurable (fun x : ℝ => (((), x) : Unit × ℝ)) := measurable_const.prodMk measurable_id
  have h : Measurable (fun z : Unit × ℝ => rowScreen N m b c₀ C₀ v z.2) :=
    measurable_rowScreen (v := fun _ : Unit => v) N m b c₀ C₀ hv'
  have h' := h.comp hs
  exact h'

private theorem integrable_rowBaseDensity (q ell : ℝ) (hq : 0 < q) {v : ℝ → ℝ} (hv : Measurable v) :
    Integrable (rowBaseDensity q ell v) spatialWindow := by
  have hi : Integrable (fun _ : ℝ => q ^ (2 * ell) / q) spatialWindow := integrable_const _
  apply hi.mono' (measurable_rowBaseDensity_fixed q ell hv).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (rowBaseDensity_bounds hq ell v x).1]
  exact (rowBaseDensity_bounds hq ell v x).2

theorem rowProposalDensity_subprobability (N : ℕ) (m b c₀ C₀ : ℝ)
    {q : ℝ} (hq : 0 < q) (ell : ℝ) (v : ℝ → ℝ) (hv : Measurable v) :
    (∀ x, 0 ≤ rowProposalDensity N m b c₀ C₀ q ell v x) ∧
      Integrable (rowProposalDensity N m b c₀ C₀ q ell v) spatialWindow ∧
      (∫ x, rowProposalDensity N m b c₀ C₀ q ell v x ∂spatialWindow) ≤ 1 := by
  have hi : IntegrableOn (rowBaseDensity q ell v) (Icc (-1 : ℝ) 1) := integrable_rowBaseDensity q ell hq hv
  obtain ⟨hpos, hInt, hmass⟩ := screened_density_subprobability
    (rowBaseDensity q ell v) (rowScreen N m b c₀ C₀ v) hi (measurable_rowScreen_fixed N m b c₀ C₀ hv)
    (fun x => (rowBaseDensity_bounds hq ell v x).1)
    (fun x => (rowScreen_bounds N m b c₀ C₀ v x).1)
    (fun x => (rowScreen_bounds N m b c₀ C₀ v x).2)
  exact ⟨fun x => (hpos x).1, hInt, hmass⟩

end SBM.SelectionSampler
