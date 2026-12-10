import SBM.Statement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set
open scoped Topology
open scoped ENNReal

namespace SBM

/-- The squared distance on the rectangle used by the archived separation estimate. -/
noncomputable def squaredDistance {Ω : Type} (u v : Field Ω) (ω : Ω) : ℝ :=
  ∫ p in (Icc (1 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3), (u ω p.1 p.2 - v ω p.1 p.2) ^ 2

theorem squaredDistance_nonneg {Ω : Type} (u v : Field Ω) (ω : Ω) :
    0 ≤ squaredDistance u v ω :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- Positive expected squared distance suffices for failure of indistinguishability. -/
theorem not_indistinguishable_of_positive_distance
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {u v : Field Ω}
    (h : 0 < ∫ ω, squaredDistance u v ω ∂P) :
    ¬Indistinguishable P u v := by
  intro heq
  have hzero : squaredDistance u v =ᵐ[P] (fun _ => 0) := by
    filter_upwards [heq] with ω hω
    unfold squaredDistance
    calc
      _ = ∫ _ in (Icc (1 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3), (0 : ℝ) := by
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
        intro p hp
        change (u ω p.1 p.2 - v ω p.1 p.2) ^ 2 = 0
        rw [hω p.1 (zero_le_one.trans hp.1.1) p.2, sub_self, zero_pow (by decide : 2 ≠ 0)]
      _ = 0 := integral_zero _ _
  rw [integral_congr_ae hzero, integral_zero] at h
  exact (lt_irrefl 0) h

/-- Assemble the target when the shared-noise construction supplies solutions
with positive expected separation. -/
theorem nonuniqueness_of_positive_distance
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} {W : WhiteNoise F} {I : WalshIntegral W}
    {u v : Field Ω} (hu : IsSolution I tent u) (hv : IsSolution I tent v)
    (h : 0 < ∫ ω, squaredDistance u v ω ∂P) : Nonuniqueness :=
  ⟨Ω, m, P, inferInstance, F, W, I, u, v, hu, hv, not_indistinguishable_of_positive_distance h⟩

/-- Tail control for truncating a nonnegative squared distance. -/
theorem sub_min_le_sq_div {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) :
    r - min r K ≤ r ^ 2 / K := by
  rcases le_total r K with h | h
  · rw [min_eq_left h, sub_self]
    exact div_nonneg (sq_nonneg _) hK.le
  · rw [min_eq_right h, le_div_iff₀ hK]
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr h), mul_nonneg hr (sub_nonneg.mpr h)]

/-- A second-moment bound controls the loss in expected separation under a cutoff. -/
theorem expected_truncation_lower_bound {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {c C K : ℝ}
    (hK : 0 < K) (hZ : Integrable Z P) (hZsq : Integrable (fun ω => Z ω ^ 2) P)
    (hnonneg : 0 ≤ᵐ[P] Z) (hlower : c ≤ ∫ ω, Z ω ∂P)
    (hupper : (∫ ω, Z ω ^ 2 ∂P) ≤ C) :
    c - C / K ≤ ∫ ω, min (Z ω) K ∂P := by
  have hmin : Integrable (fun ω => min (Z ω) K) P := hZ.inf (integrable_const K)
  have hle : (∫ ω, Z ω ∂P) - (∫ ω, min (Z ω) K ∂P) ≤ C / K := by
    rw [← integral_sub hZ hmin]
    calc
      _ ≤ ∫ ω, Z ω ^ 2 / K ∂P := by
        apply integral_mono_ae (hZ.sub hmin) (hZsq.div_const K)
        filter_upwards [hnonneg] with ω hω
        exact sub_min_le_sq_div hω hK
      _ ≤ C / K := by
        rw [integral_div]
        exact div_le_div_of_nonneg_right hupper hK.le
  linarith

/-- Positive separation survives the limit if the expectations of the bounded
truncations converge and the approximating squared distances have uniformly
bounded second moments. The approximate laws may live on different measures. -/
theorem positive_expectation_of_truncated_limit
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : ℕ → Measure Ω₁} [∀ n, IsProbabilityMeasure (P n)] {Q : Measure Ω₂}
    {Z : ℕ → Ω₁ → ℝ} {Y : Ω₂ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hZ : ∀ n, Integrable (Z n) (P n))
    (hZsq : ∀ n, Integrable (fun ω => Z n ω ^ 2) (P n))
    (hnonneg : ∀ n, 0 ≤ᵐ[P n] Z n)
    (hlower : ∀ n, c ≤ ∫ ω, Z n ω ∂P n)
    (hupper : ∀ n, (∫ ω, Z n ω ^ 2 ∂P n) ≤ C)
    [IsProbabilityMeasure Q] (hY : Integrable Y Q)
    (hlim : ∀ K > 0, Tendsto (fun n => ∫ ω, min (Z n ω) K ∂P n)
      atTop (𝓝 (∫ ω, min (Y ω) K ∂Q))) :
    0 < ∫ ω, Y ω ∂Q := by
  let K := 1 + 2 * C / c
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hcut : C / K < c := by
    apply (div_lt_iff₀ hK).2
    dsimp [K]
    field_simp
    nlinarith
  have hsep : c - C / K ≤ ∫ ω, min (Y ω) K ∂Q :=
    ge_of_tendsto (hlim K hK) (Eventually.of_forall fun n =>
      expected_truncation_lower_bound hK (hZ n) (hZsq n) (hnonneg n) (hlower n) (hupper n))
  have hmono : (∫ ω, min (Y ω) K ∂Q) ≤ ∫ ω, Y ω ∂Q :=
    integral_mono (hY.inf (integrable_const K)) hY (fun ω => min_le_left (Y ω) K)
  linarith

end SBM
