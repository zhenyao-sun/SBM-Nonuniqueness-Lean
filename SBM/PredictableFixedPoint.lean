import SBM.PredictableVersion
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory Filter
open scoped Topology ENNReal

namespace SBM

/-- A predictable field with uniformly bounded pointwise L² norm. -/
structure BoundedPredictableField {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (F : StochasticBasis Ω P) where
  val : Field Ω
  predictable : Measurable[F.predictable] (fun z : Ω × SpaceTime => val z.1 z.2.1 z.2.2)
  squareIntegrable : ∀ p : SpaceTime, MemLp (fun ω => val ω p.1 p.2) 2 P
  bounded : ∃ C : ℝ, ∀ p : SpaceTime, ‖(squareIntegrable p).toLp (fun ω => val ω p.1 p.2)‖ ≤ C

namespace BoundedPredictableField

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

noncomputable def atLp (u : BoundedPredictableField F) (p : SpaceTime) : Lp ℝ 2 P :=
  (u.squareIntegrable p).toLp (fun ω => u.val ω p.1 p.2)

theorem atLp_ae (u : BoundedPredictableField F) (p : SpaceTime) :
    (u.atLp p : Ω → ℝ) =ᵐ[P] fun ω => u.val ω p.1 p.2 :=
  (u.squareIntegrable p).coeFn_toLp

/-- The zero field is a valid starting value for predictable iteration. -/
noncomputable def zero : BoundedPredictableField F where
  val := fun _ _ _ => 0
  predictable := measurable_const
  squareIntegrable := fun _ => MemLp.zero
  bounded := ⟨0, fun _ => by
    change ‖MemLp.toLp (0 : Ω → ℝ) MemLp.zero‖ ≤ (0 : ℝ)
    rw [MemLp.toLp_zero, norm_zero]⟩

theorem zero_atLp (p : SpaceTime) : (zero (F := F)).atLp p = 0 := by
  unfold atLp zero
  change MemLp.toLp (0 : Ω → ℝ) _ = _
  exact MemLp.toLp_zero _

set_option maxHeartbeats 850000 in
/-- An invariant pointwise `Lᵖ` norm budget passes through the
predictable fixed point constructed by geometric `L²` iteration. -/
theorem exists_fixedPoint_with_pointwiseNorm [IsProbabilityMeasure P]
    (Φ : BoundedPredictableField F → BoundedPredictableField F)
    (hΦ : ∀ u v (R : ℝ), (∀ p, dist (u.atLp p) (v.atLp p) ≤ R) →
      ∀ p, dist ((Φ u).atLp p) ((Φ v).atLp p) ≤ R / 2)
    (q : ℝ≥0∞) (B : SpaceTime → ℝ≥0∞)
    (hStep : ∀ u : BoundedPredictableField F,
      (∀ p, eLpNorm (fun ω => u.val ω p.1 p.2) q P ≤ B p) →
        ∀ p, eLpNorm (fun ω => (Φ u).val ω p.1 p.2) q P ≤ B p) :
    ∃ u : BoundedPredictableField F, (∀ p, (Φ u).atLp p = u.atLp p) ∧
      ∀ p, eLpNorm (fun ω => u.val ω p.1 p.2) q P ≤ B p := by
  classical
  let U : ℕ → BoundedPredictableField F := fun n => Φ^[n] zero
  have hsucc (n : ℕ) : U (n + 1) = Φ (U n) := Function.iterate_succ_apply' _ _ _
  have hUNorm (n : ℕ) : ∀ p, eLpNorm (fun ω => (U n).val ω p.1 p.2) q P ≤ B p := by
    induction n with
    | zero => intro p; simp [U, zero]
    | succ n ih => rw [hsucc]; exact hStep _ ih
  obtain ⟨R, hR⟩ := (Φ zero).bounded
  let C := max R 0
  have hC : 0 ≤ C := le_max_right _ _
  have hstep (n : ℕ) (p : SpaceTime) :
      dist ((U n).atLp p) ((U (n + 1)).atLp p) ≤ C * (1 / 2 : ℝ) ^ n := by
    induction n generalizing p with
    | zero =>
      change dist (zero.atLp p) ((U (0 + 1)).atLp p) ≤ _
      rw [hsucc, zero_atLp, dist_zero_left, pow_zero, mul_one]
      exact (hR p).trans (le_max_left _ _)
    | succ n ih =>
      have hs := hΦ (U n) (U (n + 1)) (C * (1 / 2 : ℝ) ^ n) ih p
      rw [← hsucc n, ← hsucc (n + 1)] at hs
      simpa only [pow_succ, div_eq_mul_inv, one_mul, mul_assoc] using hs
  have hlim (p : SpaceTime) : ∃ v : Lp ℝ 2 P,
      Tendsto (fun n => (U n).atLp p) atTop (𝓝 v) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) C (by norm_num) (fun n => hstep n p))
  choose L hL using hlim
  have herror (n : ℕ) (p : SpaceTime) :
      dist ((U n).atLp p) (L p) ≤ (2 * C) * (1 / 2 : ℝ) ^ n :=
    (dist_le_of_le_geometric_of_tendsto (1 / 2) C (by norm_num) (fun n => hstep n p) (hL p) n).trans_eq
      (by ring)
  let V : Field Ω := fun ω t x => liminf (fun n => (U n).val ω t x) atTop
  have hVm : Measurable[F.predictable] (fun z : Ω × SpaceTime => V z.1 z.2.1 z.2.2) :=
    Measurable.liminf (fun n => (U n).predictable)
  have hSeq (p : SpaceTime) : ∀ᵐ ω ∂P,
      Tendsto (fun n => (U n).val ω p.1 p.2) atTop (𝓝 (L p ω)) := by
    have hall : ∀ᵐ ω ∂P, ∀ n, (U n).atLp p ω = (U n).val ω p.1 p.2 :=
      ae_all_iff.mpr fun n => (U n).atLp_ae p
    filter_upwards [hall, ae_tendsto_of_geometric_L2 (fun n => (U n).atLp p) (L p)
      (mul_nonneg (by norm_num) hC) (fun n => herror n p)] with ω hω ht
    simp_rw [← hω]
    exact ht
  have hV (p : SpaceTime) : (fun ω => V ω p.1 p.2) =ᵐ[P] (L p : Ω → ℝ) :=
    (hSeq p).mono fun _ h => h.liminf_eq
  have hVmom (p : SpaceTime) : MemLp (fun ω => V ω p.1 p.2) 2 P :=
    (memLp_congr_ae (hV p)).mpr (Lp.memLp (L p))
  let v : BoundedPredictableField F :=
    { val := V
      predictable := hVm
      squareIntegrable := hVmom
      bounded := ⟨2 * C, fun p => by
        have hvLp := (hVmom p).toLp_congr (Lp.memLp (L p)) (hV p)
        rw [hvLp, Lp.toLp_coeFn]
        have h := herror 0 p
        change dist (zero.atLp p) (L p) ≤ _ at h
        simpa [zero_atLp] using h⟩ }
  have hvLp (p : SpaceTime) : v.atLp p = L p := by
    apply Lp.ext
    exact (v.atLp_ae p).trans (hV p)
  refine ⟨v, fun p => ?_, fun p => ?_⟩
  swap
  · have hm (n : ℕ) : AEStronglyMeasurable (fun ω => (U n).val ω p.1 p.2) P :=
      ((U n).squareIntegrable p).aestronglyMeasurable
    rw [show v.val = V from rfl, eLpNorm_congr_ae (hV p)]
    exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hm (L p : Ω → ℝ) (hSeq p)).trans
      ((liminf_le_liminf (Eventually.of_forall fun n => hUNorm n p)).trans_eq (liminf_const (B p)))
  refine tendsto_nhds_unique (l := atTop) (f := fun n => (U (n + 1)).atLp p) ?_ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun n : ℕ => (2 * C) * (1 / 2 : ℝ) ^ n / 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))).div_const 2
    refine tendsto_const_nhds.squeeze ht (fun _ => dist_nonneg) (fun n => ?_)
    rw [hsucc]
    apply hΦ
    intro q
    rw [hvLp]
    exact herror n q
  · rw [hvLp]
    exact (hL p).comp (tendsto_add_atTop_nat 1)

/-- A contracting predictable update has a fixed point with equality
in `L²` at each deterministic observation site. -/
theorem exists_fixedPoint [IsProbabilityMeasure P]
    (Φ : BoundedPredictableField F → BoundedPredictableField F)
    (hΦ : ∀ u v (R : ℝ), (∀ p, dist (u.atLp p) (v.atLp p) ≤ R) →
      ∀ p, dist ((Φ u).atLp p) ((Φ v).atLp p) ≤ R / 2) :
    ∃ u : BoundedPredictableField F, ∀ p, (Φ u).atLp p = u.atLp p := by
  obtain ⟨u, h, _⟩ := exists_fixedPoint_with_pointwiseNorm Φ hΦ 2 (fun _ => ∞) (fun _ _ _ => le_top)
  exact ⟨u, h⟩

end BoundedPredictableField

end SBM
