import SBM.SelectionEnergy
import SBM.SelectionGrid
import SBM.SelectionPacking
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Finset MeasureTheory Set
open scoped BigOperators Topology
open Filter

namespace SBM.SelectionPacking

/-- Zero-based version of the archived proposal grid. -/
def gridTime (m : ℝ) (i : ℕ) : ℝ := 1 + 4 * (i : ℝ) * m

/-- The archived dyadic grid has exactly one quarter unit of proposed
mass if every index proposes. -/
theorem dyadic_grid_normalization (N : ℕ) (hN : 2 ≤ N) :
    ((2 ^ (N - 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(N : ℝ)) = 1 / 4 := by
  have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 2) * 4 := by
    calc
      _ = (2 : ℝ) ^ (N - 2 + 2) := by rw [Nat.sub_add_cancel hN]
      _ = _ := by rw [pow_add]; norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast, hpow]
  field_simp

/-- Time difference for a lag of `l` grid steps. -/
def gridLag (m : ℝ) (l : ℕ) : ℝ := 4 * (l : ℝ) * m

/-- Parabolic distance of two proposal centers on the grid. -/
noncomputable def gridDistance (m : ℝ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max (Real.sqrt |gridTime m i - gridTime m j|) |x i - x j|

private theorem gridTime_sub {m : ℝ} {i j : ℕ} (hij : j ≤ i) :
    gridTime m i - gridTime m j = gridLag m (i - j) := by
  simp only [gridTime, gridLag, Nat.cast_sub hij]
  ring

private theorem gridLag_nonneg {m : ℝ} (hm : 0 ≤ m) (l : ℕ) : 0 ≤ gridLag m l := by
  unfold gridLag
  positivity

private theorem gridLag_mono {m : ℝ} (hm : 0 ≤ m) : Monotone (gridLag m) := by
  intro a b hab
  dsimp [gridLag]
  gcongr

theorem gridDistance_nonneg (m : ℝ) (x : ℕ → ℝ) (i j : ℕ) :
    0 ≤ gridDistance m x i j :=
  (abs_nonneg _).trans (le_max_right _ _)

theorem gridDistance_of_earlier {m : ℝ} (hm : 0 ≤ m) (x : ℕ → ℝ) {i j : ℕ}
    (hij : j ≤ i) :
    gridDistance m x i j = max (Real.sqrt (gridLag m (i - j))) |x i - x j| := by
  rw [gridDistance, gridTime_sub hij, abs_of_nonneg (gridLag_nonneg hm _)]

/-- Distinct time indices have a deterministic minimum distance. -/
theorem gridDistance_lower_bound {m : ℝ} (hm : 0 ≤ m) (x : ℕ → ℝ) {i j : ℕ}
    (hij : j < i) : 2 * Real.sqrt m ≤ gridDistance m x i j := by
  have hlag : gridLag m 1 ≤ gridLag m (i - j) := gridLag_mono hm (by omega)
  rw [gridDistance_of_earlier hm x hij.le]
  refine le_trans ?_ (le_max_left _ _)
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hlag
  rw [show gridLag m 1 = 4 * m by simp [gridLag], Real.sqrt_mul (by norm_num), h4] at h
  exact h

/-- The two-time density bound on the strip `|x-y| ≤ r` gives the
scalar probability bound used in the grid summation. The integrated
strip domination is the interface for the conditional proposal law. -/
theorem pair_probability_le_of_density (f : ℝ → ℝ → ℝ) {p C m r ell : ℝ} {l : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hC : 0 ≤ C)
    (htime : Real.sqrt (gridLag m l) ≤ r)
    (hf : ∀ x y, 0 ≤ f x y)
    (hpoint : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      f x y ≤ C * gridLag m l ^ (-ell) *
        (Real.sqrt m + |x - y| + Real.sqrt (gridLag m l)))
    (hlaw : p ≤ ∫ x in Icc (-1 : ℝ) 1,
      ∫ y in Icc (-1 : ℝ) 1 ∩ Icc (x - r) (x + r), f x y) :
    p ≤ 12 * C * r ^ 2 * gridLag m l ^ (-ell) := by
  have h₁ : Real.sqrt m ≤ r := by
    refine (Real.sqrt_le_sqrt ?_).trans htime
    have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    dsimp [gridLag]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl') hm.le]
  let b := C * gridLag m l ^ (-ell) * (3 * r)
  have hb : 0 ≤ b := by
    dsimp [b]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (gridLag_nonneg hm.le _) _)) (by positivity)
  have hinner (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      (∫ y in Icc (-1 : ℝ) 1 ∩ Icc (x - r) (x + r), f x y) ≤ 2 * r * b := by
    let S := Icc (-1 : ℝ) 1 ∩ Icc (x - r) (x + r)
    have hS : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
    have hSfin : volume S ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono inter_subset_right)
    have hvol : volume.real S ≤ 2 * r := by
      refine (measureReal_mono (s₂ := Icc (x - r) (x + r)) inter_subset_right
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
      rw [Real.volume_real_Icc_of_le (by linarith)]
      linarith
    calc
      _ ≤ ∫ _ in S, b := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => hf x y)
          (integrableOn_const hSfin) ((ae_restrict_mem hS).mono fun y hy => ?_)
        have hxy : |x - y| ≤ r := abs_le.mpr ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩
        exact (hpoint x hx y hy.1).trans (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg hC (Real.rpow_nonneg (gridLag_nonneg hm.le _) _)))
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hvol hb
  refine hlaw.trans ?_
  calc
    _ ≤ ∫ _ in Icc (-1 : ℝ) 1, 2 * r * b := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg (hf x))
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) ?_
      exact (ae_restrict_mem measurableSet_Icc).mono hinner
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      dsimp [b]
      ring

/-- Sum the close-pair probabilities, grouping earlier partners by time
lag and using the scalar grid estimate. Here `D` is the coefficient
of the bound `D * r ^ 2 * gridLag m (i - j) ^ (-ell)`. -/
theorem sum_close_probabilities_le (q : ℕ → ℕ → ℝ) (n : ℕ) {D m r ell : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hD : 0 ≤ D) (h₀ : 0 ≤ ell) (h₁ : ell < 1)
    (hnorm : (n : ℝ) * m ≤ 1 / 4)
    (hzero : ∀ i < n, ∀ j < i, r < Real.sqrt (gridLag m (i - j)) → q i j = 0)
    (hpair : ∀ i < n, ∀ j < i, Real.sqrt (gridLag m (i - j)) ≤ r →
      q i j ≤ D * r ^ 2 * gridLag m (i - j) ^ (-ell)) :
    (∑ p ∈ orderedPairs (range n), m ^ 2 * q p.1 p.2) ≤
      (D / (16 * (1 - ell))) * r ^ ((4 : ℝ) - 2 * ell) := by
  classical
  let L : ℕ := ⌊r ^ 2 / (4 * m)⌋₊
  have hden : 0 < 4 * m := by positivity
  have hfloor : gridLag m L ≤ r ^ 2 := by
    have h := (le_div_iff₀ hden).mp (Nat.floor_le (div_nonneg (sq_nonneg r) hden.le))
    simpa [L, gridLag, mul_left_comm, mul_comm, mul_assoc] using h
  have hcut (l : ℕ) (h : Real.sqrt (gridLag m l) ≤ r) : l ≤ L := by
    apply (Nat.le_floor_iff (div_nonneg (sq_nonneg _) hden.le)).mpr
    apply (le_div_iff₀ hden).mpr
    have hh := (Real.sqrt_le_iff.mp h).2
    simpa [gridLag, mul_left_comm, mul_comm, mul_assoc] using hh
  let lagSum := ∑ k ∈ range L, m * gridLag m (k + 1) ^ (-ell)
  have hLagSum : lagSum ≤ (r ^ (2 : ℕ)) ^ (1 - ell) / (4 * (1 - ell)) := by
    have hgrid : lagSum ≤ gridLag m L ^ (1 - ell) / (4 * (1 - ell)) := by
      convert sum_grid_lag_rpow_le L h₀ h₁ hm using 2; simp [gridLag, mul_assoc, mul_comm]
    exact hgrid.trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (gridLag_nonneg hm.le _) hfloor
        (sub_nonneg.mpr h₁.le)) (by linarith))
  have hf (i : ℕ) (hi : i < n) :
      (∑ j ∈ (range n).filter (· < i), m ^ 2 * q i j) ≤ m * (D * r ^ 2) * lagSum := by
    let s := (range n).filter fun j => j < i ∧ Real.sqrt (gridLag m (i - j)) ≤ r
    let k (j : ℕ) := i - j - 1
    have heq : (∑ j ∈ (range n).filter (· < i), m ^ 2 * q i j) =
        ∑ j ∈ s, m ^ 2 * q i j := by
      simp only [s, sum_filter]
      apply sum_congr rfl
      intro j hj
      by_cases hj' : j < i
      · by_cases hh : Real.sqrt (gridLag m (i - j)) ≤ r
        · simp [hj', hh]
        · simp [hj', hh, hzero i hi j hj' (lt_of_not_ge hh)]
      · simp [hj']
    have hk (j : ℕ) (hj : j ∈ s) : k j ∈ range L := by
      have hj' := (mem_filter.mp hj).2
      have := hcut _ hj'.2
      exact mem_range.mpr (by dsimp [k]; omega)
    have hinj : Set.InjOn k (s : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (mem_filter.mp ha).2.1
      have hb' := (mem_filter.mp hb).2.1
      dsimp [k] at hab
      omega
    rw [heq, Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ s, m * (D * r ^ 2) * (m * gridLag m (k j + 1) ^ (-ell)) := by
        apply sum_le_sum
        intro j hj
        have hj' := (mem_filter.mp hj).2
        have hk' : k j + 1 = i - j := by dsimp [k]; omega
        rw [hk']
        calc
          _ ≤ m ^ 2 * (D * r ^ 2 * gridLag m (i - j) ^ (-ell)) :=
            mul_le_mul_of_nonneg_left (hpair i hi j hj'.1 hj'.2) (sq_nonneg _)
          _ = _ := by ring
      _ = ∑ k' ∈ s.image k, m * (D * r ^ 2) * (m * gridLag m (k' + 1) ^ (-ell)) :=
        (sum_image (f := fun j => m * (D * r ^ 2) * (m * gridLag m (j + 1) ^ (-ell))) hinj).symm
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ?_
        · intro j hj
          obtain ⟨j', hj', rfl⟩ := mem_image.mp hj
          exact hk j' hj'
        · exact mul_nonneg (by positivity)
            (mul_nonneg hm.le (Real.rpow_nonneg (gridLag_nonneg hm.le _) _))
  rw [sum_orderedPairs]
  calc
    _ ≤ ∑ _i ∈ range n, m * (D * r ^ 2) * lagSum :=
      sum_le_sum fun i hi => hf i (mem_range.mp hi)
    _ = ((n : ℝ) * m) * (D * r ^ 2) * lagSum := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ (1 / 4 : ℝ) * (D * r ^ 2) * ((r ^ (2 : ℕ)) ^ (1 - ell) / (4 * (1 - ell))) := by
      have hlag₀ : 0 ≤ lagSum := sum_nonneg fun j _ =>
        mul_nonneg hm.le (Real.rpow_nonneg (gridLag_nonneg hm.le _) _)
      gcongr
    _ = _ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le]
      norm_num
      calc
        _ = (D / (16 * (1 - ell))) * (r ^ (2 : ℝ) * r ^ (2 * (1 - ell))) := by
          field_simp
          norm_num
          ac_rfl
        _ = _ := by
          rw [← Real.rpow_add hr, show (2 : ℝ) + 2 * (1 - ell) = 4 - 2 * ell by ring]


section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- Outcomes at which both proposals occur and the two centers are close. -/
def closePairEvent (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ) (m r : ℝ) (i j : ℕ) : Set Ω :=
  (A i ∩ A j) ∩ {ω | gridDistance m (fun k => x k ω) i j ≤ r}

private theorem gridDistance_measurable {x : ℕ → Ω → ℝ} (hx : ∀ j, Measurable (x j))
    (m : ℝ) (i j : ℕ) : Measurable fun ω => gridDistance m (fun a => x a ω) i j :=
  measurable_const.max (continuous_abs.measurable.comp ((hx i).sub (hx j)))

theorem closePairEvent_measurable {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (m r : ℝ) (i j : ℕ) : MeasurableSet (closePairEvent A x m r i j) :=
  ((hA i).inter (hA j)).inter (measurableSet_le (gridDistance_measurable hx m i j) measurable_const)

omit [MeasurableSpace Ω] in
theorem closePairEvent_eq_empty_of_time {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    {m r : ℝ} (hm : 0 ≤ m) {i j : ℕ} (hij : j < i)
    (hr : r < Real.sqrt (gridLag m (i - j))) : closePairEvent A x m r i j = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ω hω
  have hd : gridDistance m (fun k => x k ω) i j ≤ r := hω.2
  rw [gridDistance_of_earlier hm _ hij.le] at hd
  exact hr.not_ge ((le_max_left _ _).trans hd)

omit [MeasurableSpace Ω] in
/-- No distinct proposals are closer than the first grid spacing in parabolic distance. -/
theorem closePairEvent_eq_empty_below_grid {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    {m r : ℝ} (hm : 0 ≤ m) {i j : ℕ} (hij : j < i)
    (hr : r < 2 * Real.sqrt m) : closePairEvent A x m r i j = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun ω hω =>
    hr.not_ge ((gridDistance_lower_bound hm (fun k => x k ω) hij).trans hω.2)

private noncomputable def pairWeight (A : ℕ → Set Ω) (m : ℝ) (ω : Ω) (p : ℕ × ℕ) : ℝ :=
  (A p.1 ∩ A p.2).indicator (fun _ => m ^ 2) ω

omit [MeasurableSpace Ω] in
private theorem pairWeight_nonneg (A : ℕ → Set Ω) (m : ℝ) (ω : Ω) (p : ℕ × ℕ) :
    0 ≤ pairWeight A m ω p := by
  classical
  simp [pairWeight, indicator_apply, apply_ite, sq_nonneg]

/-- The random weighted number of close earlier-later proposals. -/
noncomputable def proposalCloseMass (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (n : ℕ) (m r : ℝ) (ω : Ω) : ℝ :=
  closeWeight (orderedPairs (range n)) (fun p => gridDistance m (fun k => x k ω) p.1 p.2)
    (pairWeight A m ω) r

/-- The random inverse-power energy, using each earlier-later pair once. -/
noncomputable def proposalEnergy (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (n : ℕ) (m β : ℝ) (ω : Ω) : ℝ :=
  ∑ p ∈ orderedPairs (range n), pairWeight A m ω p *
    gridDistance m (fun k => x k ω) p.1 p.2 ^ (-β)

omit [MeasurableSpace Ω] in
private theorem proposalCloseMass_eq (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (n : ℕ) (m r : ℝ) (ω : Ω) :
    proposalCloseMass A x n m r ω =
      ∑ p ∈ orderedPairs (range n), (closePairEvent A x m r p.1 p.2).indicator (fun _ => m ^ 2) ω := by
  classical
  rw [proposalCloseMass, closeWeight, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : gridDistance m (fun k => x k ω) p.1 p.2 ≤ r <;>
    simp [h, pairWeight, closePairEvent, indicator_apply]

theorem proposalCloseMass_integrable {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) (m r : ℝ) : Integrable (proposalCloseMass A x n m r) Q := by
  change Integrable (fun ω => proposalCloseMass A x n m r ω) Q
  simp_rw [proposalCloseMass_eq]
  exact integrable_finset_sum _ fun p _ =>
    (integrable_const _).indicator (closePairEvent_measurable hA hx m r p.1 p.2)

/-- Express the expected close mass as a finite sum of pair probabilities. -/
theorem integral_proposalCloseMass {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) (m r : ℝ) :
    (∫ ω, proposalCloseMass A x n m r ω ∂Q) =
      ∑ p ∈ orderedPairs (range n), m ^ 2 * Q.real (closePairEvent A x m r p.1 p.2) := by
  simp_rw [proposalCloseMass_eq]
  rw [integral_finset_sum _ fun p _ =>
    (integrable_const _).indicator (closePairEvent_measurable hA hx m r p.1 p.2)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_indicator (closePairEvent_measurable hA hx m r p.1 p.2),
    setIntegral_const, smul_eq_mul, mul_comm]

/-- Use a bound on the expected two-time proposal density and the strip
law to obtain the expected close-pair estimate. Both inputs are required
only for the ordered pairs on the grid. -/
theorem integral_proposalCloseMass_le {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) {m r C ell : ℝ} (hm : 0 < m) (hr : 0 < r) (hC : 0 ≤ C)
    (h₀ : 0 ≤ ell) (h₁ : ell < 1) (hnorm : (n : ℝ) * m ≤ 1 / 4)
    (f : ℕ → ℕ → ℝ → ℝ → ℝ) (hnonneg : ∀ i j v w, 0 ≤ f i j v w)
    (hdensity : ∀ i < n, ∀ j < i, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1,
      f i j v w ≤ C * gridLag m (i - j) ^ (-ell) *
        (Real.sqrt m + |v - w| + Real.sqrt (gridLag m (i - j))))
    (hlaw : ∀ i < n, ∀ j < i, Real.sqrt (gridLag m (i - j)) ≤ r →
      Q.real (closePairEvent A x m r i j) ≤
        ∫ v in Icc (-1 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1 ∩ Icc (v - r) (v + r), f i j v w) :
    (∫ ω, proposalCloseMass A x n m r ω ∂Q) ≤
      ((12 * C) / (16 * (1 - ell))) * r ^ ((4 : ℝ) - 2 * ell) := by
  rw [integral_proposalCloseMass hA hx]
  refine sum_close_probabilities_le (fun i j => Q.real (closePairEvent A x m r i j))
    n hm hr (D := 12 * C) (by positivity) h₀ h₁ hnorm ?_ ?_
  · intro i _ j hij hr'
    change Q.real (closePairEvent A x m r i j) = 0
    rw [closePairEvent_eq_empty_of_time hm.le hij hr', measureReal_empty]
  · intro i hi j hj htime
    exact pair_probability_le_of_density (f i j) hm hr (by omega) hC htime
      (hnonneg i j) (hdensity i hi j hj) (hlaw i hi j hj htime)

private theorem lt_of_mem_gridPairs {p : ℕ × ℕ} {n : ℕ}
    (hp : p ∈ orderedPairs (range n)) : p.2 < p.1 :=
  (mem_filter.mp hp).2

private theorem pairWeight_integrable {A : ℕ → Set Ω}
    (hA : ∀ j, MeasurableSet (A j)) (m : ℝ) (p : ℕ × ℕ) :
    Integrable (fun ω => pairWeight A m ω p) Q :=
  (integrable_const _).indicator ((hA p.1).inter (hA p.2))

theorem proposalEnergy_integrable {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 ≤ β) :
    Integrable (proposalEnergy A x n m β) Q := by
  apply integrable_finset_sum
  intro p hp
  let u := 2 * Real.sqrt m
  have hu : 0 < u := mul_pos (by norm_num) (Real.sqrt_pos.mpr hm)
  have hdist (ω : Ω) : u ≤ gridDistance m (fun k => x k ω) p.1 p.2 :=
    gridDistance_lower_bound hm.le _ (lt_of_mem_gridPairs hp)
  refine (integrable_const (m ^ 2 * u ^ (-β))).mono' ?_ ?_
  · exact ((pairWeight_integrable hA m p).1.mul
      ((gridDistance_measurable hx m p.1 p.2).pow_const (-β)).aestronglyMeasurable)
  · apply ae_of_all
    intro ω
    have hpow := Real.rpow_le_rpow_of_exponent_nonpos hu (hdist ω) (neg_nonpos.mpr hβ)
    have hp₀ := Real.rpow_nonneg (gridDistance_nonneg m (fun k => x k ω) p.1 p.2) (-β)
    rw [Real.norm_of_nonneg (mul_nonneg (pairWeight_nonneg A m ω p) hp₀)]
    refine (mul_le_mul_of_nonneg_left hpow (pairWeight_nonneg A m ω p)).trans ?_
    apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.le _)
    classical
    simp only [pairWeight, indicator_apply]
    split <;> simp [sq_nonneg]

private theorem card_gridPairs (n : ℕ) :
    (orderedPairs (range n)).card * 2 = n * (n - 1) := by
  have h (a : ℕ) (ha : a ∈ range n) : (range n).filter (· < a) = range a := by
    ext j
    simp only [mem_filter, Finset.mem_range] at *
    omega
  have hcard : (orderedPairs (range n)).card = ∑ a ∈ range n, a := by
    have hcount : (orderedPairs (range n)).card = ∑ _p ∈ orderedPairs (range n), (1 : ℕ) := by simp
    rw [hcount, sum_orderedPairs]
    refine sum_congr rfl fun a ha => ?_
    rw [h a ha]
    simp
  rw [hcard, sum_range_id_mul_two]

omit [MeasurableSpace Ω] in
private theorem total_pairWeight_le (A : ℕ → Set Ω) {m : ℝ} (hm : 0 ≤ m) (n : ℕ)
    (hnorm : (n : ℝ) * m ≤ 1 / 4) (ω : Ω) :
    (∑ p ∈ orderedPairs (range n), pairWeight A m ω p) ≤ 1 / 32 := by
  have hcard : ((orderedPairs (range n)).card : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by
    have h := (card_gridPairs n).le.trans (Nat.mul_le_mul_left n (Nat.sub_le ..))
    exact_mod_cast (show (orderedPairs (range n)).card * 2 ≤ n ^ 2 by simpa [pow_two] using h)
  have hm₀ : 0 ≤ (n : ℝ) * m := by positivity
  calc
    _ ≤ ∑ _p ∈ orderedPairs (range n), m ^ 2 := by
      refine sum_le_sum fun p _ => ?_
      classical
      simp only [pairWeight, indicator_apply]
      split <;> simp [sq_nonneg]
    _ = ((orderedPairs (range n)).card : ℝ) * m ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ((n : ℝ) * m) ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg m)]
    _ ≤ _ := by
      have h := pow_le_pow_left₀ hm₀ hnorm 2
      nlinarith

omit [MeasurableSpace Ω] in
/-- The bound for scales where the two-time density estimate is unavailable.
It only uses the time separation on the finite grid. -/
theorem proposalEnergy_le_of_grid_cutoff (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (n : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 ≤ β) (hnorm : (n : ℝ) * m ≤ 1 / 4) (ω : Ω) :
    proposalEnergy A x n m β ω ≤ (1 / 32 : ℝ) * (2 * Real.sqrt m) ^ (-β) := by
  unfold proposalEnergy
  calc
    _ ≤ ∑ p ∈ orderedPairs (range n), pairWeight A m ω p * (2 * Real.sqrt m) ^ (-β) :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_nonpos (by positivity)
          (gridDistance_lower_bound hm.le _ (lt_of_mem_gridPairs hp)) (neg_nonpos.mpr hβ))
        (pairWeight_nonneg A m ω p)
    _ = _ * (2 * Real.sqrt m) ^ (-β) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (total_pairWeight_le A hm.le n hnorm ω) (by positivity)

/-- A single deterministic cutoff works for every outcome. Integrating
the finite dyadic estimate therefore uses only expected close-pair
bounds, rather than pointwise bounds on that random count. -/
theorem integral_proposalEnergy_le {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) {m β α C : ℝ} (hm : 0 < m) (hβ : 0 ≤ β) (hβα : β < α)
    (hC : 0 ≤ C) (hnorm : (n : ℝ) * m ≤ 1 / 4)
    (hclose : ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∫ ω, proposalCloseMass A x n m r ω ∂Q) ≤ C * r ^ α) :
    (∫ ω, proposalEnergy A x n m β ω ∂Q) ≤
      1 / 32 + C * (2 : ℝ) ^ β / (1 - (2 : ℝ) ^ (β - α)) := by
  let u := 2 * Real.sqrt m
  have hu : 0 < u := mul_pos (by norm_num) (Real.sqrt_pos.mpr hm)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hu (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hscale : dyadicRadius L < u := by
    rw [dyadicRadius, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow]
    exact hL
  let T (ω : Ω) := ∑ p ∈ orderedPairs (range n), pairWeight A m ω p
  let shell (k : ℕ) (ω : Ω) :=
    (dyadicRadius (k + 1)) ^ (-β) * proposalCloseMass A x n m (dyadicRadius k) ω
  have hTi : Integrable T Q := integrable_finset_sum _ fun p _ => pairWeight_integrable hA m p
  have hSi (k : ℕ) : Integrable (shell k) Q :=
    (proposalCloseMass_integrable hA hx n m (dyadicRadius k)).const_mul _
  have hpoint (ω : Ω) : proposalEnergy A x n m β ω ≤ T ω + ∑ k ∈ range L, shell k ω :=
    inversePowerEnergy_le_dyadic (orderedPairs (range n))
      (fun p => gridDistance m (fun j => x j ω) p.1 p.2) (pairWeight A m ω) L hβ
      (fun p _ => pairWeight_nonneg A m ω p)
      (fun p hp => hscale.trans_le (gridDistance_lower_bound hm.le _ (lt_of_mem_gridPairs hp)))
  have hT : (∫ ω, T ω ∂Q) ≤ 1 / 32 := by
    have h := integral_mono hTi (integrable_const (1 / 32 : ℝ)) (total_pairWeight_le A hm.le n hnorm)
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using h
  calc
    _ ≤ ∫ ω, T ω + ∑ k ∈ range L, shell k ω ∂Q :=
      integral_mono (proposalEnergy_integrable hA hx n hm hβ)
        (hTi.add (integrable_finset_sum _ fun k _ => hSi k)) hpoint
    _ = (∫ ω, T ω ∂Q) + ∑ k ∈ range L, (dyadicRadius (k + 1)) ^ (-β) *
          ∫ ω, proposalCloseMass A x n m (dyadicRadius k) ω ∂Q := by
      rw [integral_add hTi (integrable_finset_sum _ fun k _ => hSi k),
        integral_finset_sum _ fun k _ => hSi k]
      simp_rw [shell, integral_const_mul]
    _ ≤ _ := add_le_add hT (dyadic_sum_le hC hβα hclose L)

/-- Proposals present in one outcome. Spatial coordinates at indices without
a proposal can have arbitrary values. -/
noncomputable def gridProposals (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) : Finset ℕ := by
  classical
  exact (range n).filter fun i => ω ∈ A i

/-- The archived ordered selection rule applied to one outcome. -/
noncomputable def gridAccepted (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (n : ℕ) (m β K : ℝ) (ω : Ω) : Finset ℕ :=
  accepted (gridProposals A n ω)
    (fun i j => m * gridDistance m (fun k => x k ω) i j ^ (-β)) K n

/-- The number of selected indices multiplied by their common mass. -/
def gridMass (m : ℝ) (s : Finset ℕ) : ℝ := (s.card : ℝ) * m

omit [MeasurableSpace Ω] in
private theorem mem_gridProposals {A : ℕ → Set Ω} {n i : ℕ} {ω : Ω} :
    i ∈ gridProposals A n ω ↔ i < n ∧ ω ∈ A i := by
  classical
  simp [gridProposals, Finset.mem_range]

omit [MeasurableSpace Ω] in
private theorem energy_eq_sum_proposals (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (n : ℕ) (m β : ℝ) (ω : Ω) :
    (∑ p ∈ orderedPairs (gridProposals A n ω),
      m ^ 2 * gridDistance m (fun k => x k ω) p.1 p.2 ^ (-β)) =
      proposalEnergy A x n m β ω := by
  classical
  have h : orderedPairs (gridProposals A n ω) =
      (orderedPairs (range n)).filter (fun p => ω ∈ A p.1 ∩ A p.2) := by
    ext p
    have hp (s : Finset ℕ) : p ∈ s.product s ↔ p.1 ∈ s ∧ p.2 ∈ s := Finset.mem_product
    simp only [orderedPairs, mem_filter, hp, mem_gridProposals, Finset.mem_range, mem_inter_iff]
    tauto
  rw [h, sum_filter, proposalEnergy]
  refine sum_congr rfl fun p _ => ?_
  by_cases h' : ω ∈ A p.1 ∩ A p.2 <;> simp [pairWeight, h']

omit [MeasurableSpace Ω] in
private theorem accepted_subset (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (n : ℕ) (m β K : ℝ) (ω : Ω) : gridAccepted A x n m β K ω ⊆ gridProposals A n ω :=
  fun _ hi => mem_proposals_of_mem_accepted hi

private theorem measurable_mem_accepted {P : Ω → Finset ℕ} {cost : Ω → ℕ → ℕ → ℝ}
    (hP : ∀ i, MeasurableSet {ω | i ∈ P ω})
    (hcost : ∀ i j, Measurable (fun ω => cost ω i j)) (K : ℝ) (t : ℕ) :
    ∀ i, MeasurableSet {ω | i ∈ accepted (P ω) (cost ω) K t} := by
  classical
  induction t with
  | zero => simp [accepted]
  | succ t ih =>
    intro i
    let total (ω : Ω) := ∑ j ∈ accepted (P ω) (cost ω) K t, cost ω t j
    have htotal : Measurable total := by
      have heq (ω : Ω) : accepted (P ω) (cost ω) K t =
          (range t).filter (fun j => j ∈ accepted (P ω) (cost ω) K t) := by
        ext j
        exact ⟨fun h => mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_mem_accepted h), h⟩,
          fun h => (mem_filter.mp h).2⟩
      have heq' : total = fun ω => ∑ j ∈ range t,
          {v | j ∈ accepted (P v) (cost v) K t}.indicator (fun v => cost v t j) ω := by
        funext ω
        simp only [total]
        rw [heq ω, sum_filter]
        exact sum_congr rfl fun j _ => by simp [indicator_apply]
      rw [heq']
      exact Finset.measurable_fun_sum _ fun j _ => (hcost t j).indicator (ih j)
    let good := {ω | t ∈ P ω} ∩ {ω | total ω ≤ K}
    have hg : MeasurableSet good := (hP t).inter (measurableSet_le htotal measurable_const)
    have heq : {ω | i ∈ accepted (P ω) (cost ω) K (t + 1)} =
        {ω | i ∈ accepted (P ω) (cost ω) K t} ∪ (good ∩ {ω | i = t}) := by
      ext ω
      have aux : ω ∈ good ↔ t ∈ P ω ∧ total ω ≤ K := by rfl
      change (i ∈ accepted (P ω) (cost ω) K (t + 1)) ↔
        i ∈ accepted (P ω) (cost ω) K t ∨ (ω ∈ good ∧ i = t)
      rw [aux]
      change (i ∈ (if t ∈ P ω ∧ total ω ≤ K then insert t (accepted (P ω) (cost ω) K t)
        else accepted (P ω) (cost ω) K t)) ↔ _
      by_cases h : t ∈ P ω ∧ total ω ≤ K <;> simp [h, or_comm]
    rw [heq]
    exact (ih i).union (hg.inter (MeasurableSet.const _))

theorem gridAccepted_measurable {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) (m β K : ℝ) (i : ℕ) :
    MeasurableSet {ω | i ∈ gridAccepted A x n m β K ω} := by
  apply measurable_mem_accepted _ _ K n i
  · intro j
    have h : {ω | j ∈ gridProposals A n ω} = {ω | j < n} ∩ A j := by ext; simp [mem_gridProposals]
    rw [h]
    exact (MeasurableSet.const _).inter (hA j)
  · intro a b
    exact measurable_const.mul ((gridDistance_measurable hx m a b).pow_const (-β))

omit [MeasurableSpace Ω] in
private theorem gridMass_eq_sum (S : Ω → Finset ℕ) (n : ℕ) (m : ℝ)
    (hS : ∀ ω, S ω ⊆ range n) (ω : Ω) :
    gridMass m (S ω) = ∑ i ∈ range n, {v | i ∈ S v}.indicator (fun _ => m) ω := by
  classical
  have h : (range n).filter (fun i => i ∈ S ω) = S ω := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨hS ω hi, hi⟩⟩
  simp only [indicator_apply, mem_setOf_eq, ← sum_filter, h, sum_const, nsmul_eq_mul, gridMass]

private theorem gridMass_integrable (S : Ω → Finset ℕ) (n : ℕ) (m : ℝ)
    (hS : ∀ ω, S ω ⊆ range n) (hSm : ∀ i, MeasurableSet {ω | i ∈ S ω}) :
    Integrable (fun ω => gridMass m (S ω)) Q := by
  simp_rw [gridMass_eq_sum S n m hS]
  exact integrable_finset_sum _ fun j _ => (integrable_const m).indicator (hSm j)

/-- On the normalized grid, the one-time proposal lower bound gives
expected proposed mass at least `p / 4`. -/
theorem proposed_mass_lower {A : ℕ → Set Ω} (hA : ∀ j, MeasurableSet (A j))
    (n : ℕ) {m p : ℝ} (hm : 0 ≤ m) (hnorm : (n : ℝ) * m = 1 / 4)
    (hp : ∀ j < n, p ≤ Q.real (A j)) :
    p / 4 ≤ ∫ ω, gridMass m (gridProposals A n ω) ∂Q := by
  have hsub (ω : Ω) : gridProposals A n ω ⊆ range n :=
    fun _ hj => Finset.mem_range.mpr (mem_gridProposals.mp hj).1
  simp_rw [gridMass_eq_sum (gridProposals A n) n m hsub]
  have heq (j : ℕ) (hj : j ∈ range n) : {ω | j ∈ gridProposals A n ω} = A j := by
    ext
    simp [mem_gridProposals, Finset.mem_range.mp hj]
  rw [integral_finset_sum _ fun j hj => (integrable_const m).indicator (heq j hj ▸ hA j)]
  calc
    _ = ∑ _j ∈ range n, m * p := by simp [nsmul_eq_mul, ← mul_assoc, hnorm]; ring
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      rw [heq j hj, integral_indicator (hA j), setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hp j (Finset.mem_range.mp hj)) hm

/-- The pointwise pair charge gives expected retained mass after subtracting
the expected pair energy divided by the threshold. -/
theorem integral_gridAccepted_ge {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) {m β K : ℝ} (hm : 0 < m) (hβ : 0 ≤ β) (hK : 0 < K) :
    (∫ ω, gridMass m (gridProposals A n ω) ∂Q) -
      (∫ ω, proposalEnergy A x n m β ω ∂Q) / K ≤
      ∫ ω, gridMass m (gridAccepted A x n m β K ω) ∂Q := by
  have hP (ω : Ω) : gridProposals A n ω ⊆ range n :=
    fun _ hj => Finset.mem_range.mpr (mem_gridProposals.mp hj).1
  have haccepted (ω : Ω) : gridAccepted A x n m β K ω ⊆ range n := (accepted_subset ..).trans (hP ω)
  have hPi : Integrable (fun ω => gridMass m (gridProposals A n ω)) Q := by
    refine gridMass_integrable _ n m hP fun j => ?_
    have h : {ω | j ∈ gridProposals A n ω} = {ω | j < n} ∩ A j := by ext; simp [mem_gridProposals]
    rw [h]
    exact (MeasurableSet.const _).inter (hA j)
  have hEi := proposalEnergy_integrable (Q := Q) hA hx n hm hβ
  have hAi := gridMass_integrable (Q := Q) _ n m haccepted (gridAccepted_measurable hA hx n m β K)
  have hpoint (ω : Ω) : gridMass m (gridProposals A n ω) -
      proposalEnergy A x n m β ω / K ≤ gridMass m (gridAccepted A x n m β K ω) := by
    have hbound : ∀ a ∈ gridProposals A n ω, a < n := fun _ ha => (mem_gridProposals.mp ha).1
    have hc := rejection_charge_energy (β := β) (m := m) (K := K)
      (gridDistance m (fun k => x k ω)) hbound hK hm.le (gridDistance_nonneg m _)
    rw [energy_eq_sum_proposals] at hc
    change ((gridProposals A n ω \ gridAccepted A x n m β K ω).card : ℝ) * m ≤ _ at hc
    have hsub := accepted_subset A x n m β K ω
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), sub_mul] at hc
    unfold gridMass
    linarith only [hc]
  have h := integral_mono (hPi.sub (hEi.div_const K)) hAi hpoint
  rw [integral_sub' hPi (hEi.div_const K), integral_div] at h
  exact h

/-- If the limiting proposal probability is at least `p` and the energy
budget is `B`, the threshold choice leaves at least `p / 8` mass in
expectation. -/
theorem integral_gridAccepted_ge_half {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) {m β K p B : ℝ} (hm : 0 < m) (hβ : 0 ≤ β) (hK : 0 < K)
    (hnorm : (n : ℝ) * m = 1 / 4) (hp : ∀ j < n, p ≤ Q.real (A j))
    (hE : (∫ ω, proposalEnergy A x n m β ω ∂Q) ≤ B) (hthreshold : B / K ≤ p / 8) :
    p / 8 ≤ ∫ ω, gridMass m (gridAccepted A x n m β K ω) ∂Q := by
  have hmass := proposed_mass_lower hA n hm.le hnorm hp
  have hcharge := integral_gridAccepted_ge (Q := Q) hA hx n hm hβ hK
  have hE' := (div_le_div_of_nonneg_right hE hK.le).trans hthreshold
  linarith only [hmass, hcharge, hE']

/-- The one-time frequency and two-time density inputs yield a retained mass
bound with an energy constant independent of the grid depth. -/
theorem integral_gridAccepted_ge_of_density {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j))
    (n : ℕ) {m β K p C ell : ℝ} (hm : 0 < m) (hβ : 0 ≤ β)
    (hβα : β < 4 - 2 * ell) (hK : 0 < K) (hC : 0 ≤ C)
    (h₀ : 0 ≤ ell) (h₁ : ell < 1) (hnorm : (n : ℝ) * m = 1 / 4)
    (hp : ∀ j < n, p ≤ Q.real (A j))
    (f : ℕ → ℕ → ℝ → ℝ → ℝ) (hnonneg : ∀ i j v w, 0 ≤ f i j v w)
    (hdensity : ∀ i < n, ∀ j < i, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1,
      f i j v w ≤ C * gridLag m (i - j) ^ (-ell) *
        (Real.sqrt m + |v - w| + Real.sqrt (gridLag m (i - j))))
    (hlaw : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ i < n, ∀ j < i,
      Real.sqrt (gridLag m (i - j)) ≤ r →
      Q.real (closePairEvent A x m r i j) ≤
        ∫ v in Icc (-1 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1 ∩ Icc (v - r) (v + r), f i j v w)
    (hthreshold :
      (1 / 32 + ((12 * C) / (16 * (1 - ell))) * (2 : ℝ) ^ β /
        (1 - (2 : ℝ) ^ (β - (4 - 2 * ell)))) / K ≤ p / 8) :
    p / 8 ≤ ∫ ω, gridMass m (gridAccepted A x n m β K ω) ∂Q := by
  have hc : 0 ≤ (12 * C) / (16 * (1 - ell)) :=
    div_nonneg (by positivity) (by linarith)
  refine integral_gridAccepted_ge_half hA hx n hm hβ hK hnorm hp ?_ hthreshold
  refine integral_proposalEnergy_le hA hx n hm hβ hβα hc hnorm.le ?_
  intro r hr hr'
  exact integral_proposalCloseMass_le hA hx n hm hr hC h₀ h₁ hnorm.le f hnonneg hdensity
    (hlaw r hr hr')

end Probability

/-- At fixed grid spacing, convergence of proposed mass and pair energy
transfers a strict margin to the regularized laws. The retained masses
need only satisfy the charging inequality. -/
theorem eventually_retained_mass_lower {ι : Type*} {l : Filter ι}
    {proposed energy retained : ι → ℝ} {P E K p : ℝ} (hp : 0 < p)
    (hP : Filter.Tendsto proposed l (𝓝 P)) (hE : Filter.Tendsto energy l (𝓝 E))
    (hprob : p / 4 ≤ P) (hbudget : E / K ≤ p / 16)
    (hcharge : ∀ᶠ i in l, proposed i - energy i / K ≤ retained i) :
    ∀ᶠ i in l, p / 8 ≤ retained i := by
  have ht := hP.sub (hE.div_const K)
  have hm : p / 8 < P - E / K := by linarith
  filter_upwards [ht.eventually (lt_mem_nhds hm), hcharge] with i hi hi'
  exact hi.le.trans hi'

end SBM.SelectionPacking
