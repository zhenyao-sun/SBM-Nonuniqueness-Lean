import SBM.SelectionSignLaw
import SBM.TiltedMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory Set Filter
open scoped BigOperators ENNReal
open SBM.SelectionSignProjection

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The accumulated density at a grid boundary is the product of the
completed interval likelihoods. -/
noncomputable def chronologicalDensity (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range n, D i ω

omit [IsProbabilityMeasure P] in
theorem chronologicalDensity_mem_Icc (D : ℕ → Ω → ℝ)
    (hD : ∀ i, ∀ᵐ ω ∂P, D i ω ∈ Icc (1 / 2 : ℝ) (3 / 2)) (n : ℕ) :
    ∀ᵐ ω ∂P, chronologicalDensity D n ω ∈ Icc ((1 / 2 : ℝ) ^ n) ((3 / 2 : ℝ) ^ n) := by
  filter_upwards [ae_all_iff.mpr hD] with ω hω
  unfold chronologicalDensity
  constructor
  · calc
      _ = ∏ _i ∈ Finset.range n, (1 / 2 : ℝ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => (hω i).1)
  · calc
      _ ≤ ∏ _i ∈ Finset.range n, (3 / 2 : ℝ) :=
        Finset.prod_le_prod (fun i _ => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hω i).1)
          (fun i _ => (hω i).2)
      _ = _ := by rw [Finset.prod_const, Finset.card_range]

theorem chronologicalDensity_integrable (D : ℕ → Ω → ℝ) (hD : ∀ i, Measurable (D i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, D i ω ∈ Icc (1 / 2 : ℝ) (3 / 2)) (n : ℕ) :
    Integrable (chronologicalDensity D n) P := by
  have hm : Measurable (chronologicalDensity D n) := Finset.measurable_prod _ fun i _ => hD i
  refine (integrable_const ((3 / 2 : ℝ) ^ n)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [chronologicalDensity_mem_Icc D hbound n] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n).trans hω.1)]
  exact hω.2

/-- Multiplying the next likelihood into the accumulated likelihood
preserves its conditional expectation at the grid boundary. -/
theorem chronologicalDensity_condExp_succ
    (F : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (t : ℕ → ℝ)
    (ht : Monotone t) (D : ℕ → Ω → ℝ)
    (hD : ∀ i, Measurable[F (t (i + 1))] (D i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, D i ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hmean : ∀ i, P[D i | F (t i)] =ᵐ[P] 1) (n : ℕ) :
    P[chronologicalDensity D (n + 1) | F (t n)] =ᵐ[P] chronologicalDensity D n := by
  have hprev : Measurable[F (t n)] (chronologicalDensity D n) := by
    unfold chronologicalDensity
    exact Finset.measurable_prod _ fun i hi =>
      (hD i).mono (F.mono (ht (Finset.mem_range.mp hi))) le_rfl
  have hprod : ∀ᵐ ω ∂P, ‖chronologicalDensity D n ω‖ ≤ (3 / 2 : ℝ) ^ n := by
    filter_upwards [chronologicalDensity_mem_Icc D hbound n] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n).trans hω.1)]
    exact hω.2
  have hDi : Integrable (D n) P := by
    refine (integrable_const (3 / 2 : ℝ)).mono' ((hD n).mono (F.le _) le_rfl).aestronglyMeasurable ?_
    filter_upwards [hbound n] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hω.1)] using hω.2
  have hstep : chronologicalDensity D (n + 1) = chronologicalDensity D n * D n := by
    funext ω
    exact Finset.prod_range_succ (fun i => D i ω) n
  rw [hstep]
  have hpull := condExp_stronglyMeasurable_mul_of_bound (F.le (t n))
    hprev.stronglyMeasurable hDi ((3 / 2 : ℝ) ^ n) hprod
  filter_upwards [hpull, hmean n] with ω hp hm
  simpa only [Pi.mul_apply, hm, Pi.one_apply, mul_one] using hp

/-- On fixed signs, the tilted law is a probability at every
chronological prefix. -/
theorem chronologicalDensity_integral_eq_one
    (F : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (t : ℕ → ℝ)
    (ht : Monotone t) (D : ℕ → Ω → ℝ)
    (hD : ∀ i, Measurable[F (t (i + 1))] (D i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, D i ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hmean : ∀ i, P[D i | F (t i)] =ᵐ[P] 1) (n : ℕ) :
    (∫ ω, chronologicalDensity D n ω ∂P) = 1 := by
  induction n with
  | zero => simp [chronologicalDensity]
  | succ n hn =>
    rw [← integral_condExp (F.le (t n))]
    exact (integral_congr_ae (chronologicalDensity_condExp_succ F t ht D hD hbound hmean n)).trans hn

/-- Future interval likelihoods leave the entire law through the
given grid boundary unchanged. -/
theorem chronologicalLikelihood_apply_past
    (F : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (t : ℕ → ℝ)
    (ht : Monotone t) (D : ℕ → Ω → ℝ)
    (hD : ∀ i, Measurable[F (t (i + 1))] (D i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, D i ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hmean : ∀ i, P[D i | F (t i)] =ᵐ[P] 1)
    {j n : ℕ} (hjn : j ≤ n) {A : Set Ω} (hA : MeasurableSet[F (t j)] A) :
    likelihoodMeasure P (chronologicalDensity D n) A =
      likelihoodMeasure P (chronologicalDensity D j) A := by
  have hDA := F.le (t j) A hA
  have hLi := chronologicalDensity_integrable D (fun i => (hD i).mono (F.le _) le_rfl) hbound
  have hval (i : ℕ) :
      likelihoodMeasure P (chronologicalDensity D i) A = ENNReal.ofReal
        (∫ ω in A, chronologicalDensity D i ω ∂P) := by
    rw [likelihoodMeasure, withDensity_apply _ hDA]
    symm
    exact ofReal_integral_eq_lintegral_ofReal (hLi i).integrableOn
      (ae_restrict_of_ae ((chronologicalDensity_mem_Icc D hbound i).mono fun _ h =>
        (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i).trans h.1))
  induction n, hjn using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    refine Eq.trans ?_ ih
    rw [hval (k + 1), hval k]
    congr 1
    rw [← setIntegral_condExp (F.le (t k)) (hLi (k + 1)) (F.mono (ht hjk) A hA)]
    exact integral_congr_ae
      (ae_restrict_of_ae (chronologicalDensity_condExp_succ F t ht D hD hbound hmean k))

/-- Averaging all sign sequences cancels the full product density
when the two factors in each interval sum to two at the same sample. -/
theorem signMean_prod_sourceDensities {n : ℕ} (D : Fin n → Bool → ℝ)
    (hD : ∀ i, D i true + D i false = 2) :
    signMean (fun s : Signs n => ∏ i, D i (s i)) = 1 := by
  induction n with
  | zero => simp [signMean]
  | succ n ih =>
    rw [signMean_succ]
    have hs' := ih (fun i b => D i.succ b) (fun i => hD i.succ)
    have hcons (b : Bool) :
        (fun s : Signs n => ∏ i, D i (Fin.cons (α := fun _ => Bool) b s i)) =
        (fun s : Signs n => D 0 b • ∏ i, D i.succ (s i)) := by
      funext s
      rw [Fin.prod_univ_succ]
      rfl
    rw [hcons true, hcons false, signMean_smul, signMean_smul, hs']
    simp only [smul_eq_mul, mul_one, hD]
    norm_num

end SBM
