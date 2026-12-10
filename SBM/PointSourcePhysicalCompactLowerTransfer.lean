import SBM.FinitePointSourceKilledHeatKernel
import SBM.PointSourceStationaryHeatSeriesConjugation
import SBM.InfinitePointSourceFiniteDifference

open MeasureTheory Set
open scoped Nat NNReal

namespace SBM

/-- Formulation of the ordered-moment identity for a full bridge law,
for a single space-time coefficient. The right side is already defined
by normalized finite-dimensional heat transitions. -/
structure HeatBridgeOrderedMoments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (γ : Ω → ℝ → ℝ) (A : ℝ × ℝ → ℝ) (a s y x : ℝ) : Prop where
  measurable_cost : Measurable (fun ω => ∫ r in a..s, A (r, γ ω r))
  bounded_cost : ∃ M : ℝ, ∀ ω, |∫ r in a..s, A (r, γ ω r)| ≤ M
  moment : ∀ n : ℕ, (∫ ω, (∫ r in a..s, A (r, γ ω r)) ^ n / (n ! : ℝ) ∂μ) =
    pointMassHeatBridgeTerm A a y n s x

private theorem bounded_pathPotential_integrable {A : ℝ × ℝ → ℝ}
    (hA : Measurable A) {γ : ℝ → ℝ} (hγ : Measurable γ)
    {a s M : ℝ} (has : a ≤ s)
    (hM : ∀ r ∈ Ioc a s, ∀ x, |A (r, x)| ≤ M) :
    IntervalIntegrable (fun r => A (r, γ r)) volume a s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
  exact (integrableOn_const (C := M) (by simp)).mono'
    (hA.comp (measurable_id.prodMk hγ)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by simpa only [Real.norm_eq_abs] using hM r hr _)

private theorem integral_selfSimilar_constant {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (B : ℝ) :
    (∫ r in a..s, B / r) = B * (Real.log s - Real.log a) := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv]
  · congr 1
    rw [Real.log_div (ha.trans_le has).ne' ha.ne']
  · rw [uIcc_of_le has]
    exact fun h => ha.not_ge h.1

/-- Compare the finite-source kernel against the stationary physical one
on the same bridge law. Its only path-law input is the ordered-moment
identity for the two indicated coefficients. -/
theorem pointSourcePhysicalStationaryKernel_le_finite_of_bridgeMoments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → ℝ → ℝ) (hγ : ∀ ω, Measurable (γ ω))
    {F : ℝ → ℝ} (hF : Continuous F) {B q a s y x : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
      ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ z, F z - v (1, z) ∈ Icc 0 e)
    (hq : 0 ≤ q) (ha : 0 < a) (has : a < s)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    (hfinite : HeatBridgeOrderedMoments μ γ (-v) a s y x)
    (hstat : HeatBridgeOrderedMoments μ γ (fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1)
      a s y x) :
    pointSourcePhysicalStationaryKernel F B a s y x ≤ finitePointSourceKilledHeatKernel v a s y x := by
  obtain ⟨M, hbM⟩ := hfinite.bounded_cost
  obtain ⟨N, hbN⟩ := hstat.bounded_cost
  rw [pointSourcePhysicalStationaryKernel_eq_dampedSeries F ha has,
    finitePointSourceKilledHeatKernel,
    pointMassHeatSeries_eq_pathWeight_of_moments μ _ has y x hstat.measurable_cost hbN hstat.moment,
    pointMassHeatSeries_eq_pathWeight_of_moments μ _ has y x hfinite.measurable_cost hbM hfinite.moment,
    mul_left_comm (Real.exp _) (heatKernel _ _), ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
  apply integral_mono
  · apply Integrable.const_mul
    refine (integrable_const (Real.exp N)).mono' hstat.measurable_cost.exp.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbN ω))
  · refine (integrable_const (Real.exp M)).mono' hfinite.measurable_cost.exp.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbM ω))
  intro ω
  dsimp only
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  let j (r : ℝ) := (B - F (γ ω r / Real.sqrt r)) / r
  let k (r : ℝ) := (-v) (r, γ ω r)
  have hji : IntervalIntegrable j volume a s := by
    apply bounded_pathPotential_integrable
      (A := fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1) (by fun_prop)
      (hγ ω) has.le (M := B / a)
    intro r hr z
    have hr₀ := ha.trans hr.1
    have hFB' := hFB (z / Real.sqrt r)
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hFB'.2) hr₀.le)]
    exact (div_le_div_of_nonneg_right (sub_le_self _ hFB'.1) hr₀.le).trans
      (div_le_div_of_nonneg_left ((le_trans hFB'.1 hFB'.2)) ha hr.1.le)
  have hki : IntervalIntegrable k volume a s := by
    apply bounded_pathPotential_integrable hv.1.neg (hγ ω) has.le (M := q * heatKernel a 0)
    intro r hr z
    obtain ⟨h₀, h₁⟩ := hv.2.1 r (ha.trans hr.1) z
    simp only [abs_neg, abs_of_nonneg h₀]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      ((heatKernel_le_at_zero (ha.trans hr.1) _).trans (heatKernel_zero_antitone ha hr.1.le)) hq)
  have hjk := hji.sub hki
  have hconst : IntervalIntegrable (fun r => B / r) volume a s := by
    have hc : ContinuousOn (fun r : ℝ => B / r) (Icc a s) :=
      continuousOn_const.div continuousOn_id (fun r hr => (ha.trans_le hr.1).ne')
    exact hc.intervalIntegrable_of_Icc has.le
  have hend := intervalIntegral.integral_mono_on has.le hjk hconst (fun r hr => by
    have hr₀ := ha.trans_le hr.1
    have h := finitePointSource_le_infinite hconv hq hv hr₀ (γ ω r)
    change v (r, γ ω r) ≤ F (γ ω r / Real.sqrt r) / r at h
    change (B - F (γ ω r / Real.sqrt r)) / r - -v (r, γ ω r) ≤ B / r
    rw [sub_div]
    linarith)
  rw [intervalIntegral.integral_sub hji hki, integral_selfSimilar_constant ha has.le] at hend
  change -(B * (Real.log s - Real.log a)) + (∫ r in a..s, j r) ≤ ∫ r in a..s, k r
  linarith

/-- The archived point-to-point lower bound with the exact principal
exponent, conditional on realizing the two ordered-moment sequences
on a common bridge law. -/
theorem exists_finitePointSourceKilledHeatKernel_compact_lower_of_bridgeMoments
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2)
    (Ω : Type*) [MeasurableSpace Ω] :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {a s y x : ℝ}, (q ^ 2)⁻¹ ≤ a → a ≤ 2 * (q ^ 2)⁻¹ → 4 * a ≤ s →
          |y| ≤ q⁻¹ → |x| ≤ R * Real.sqrt s →
          (∀ (μ : Measure Ω) [IsProbabilityMeasure μ], ∀ γ : Ω → ℝ → ℝ,
            (∀ ω, Measurable (γ ω)) →
            HeatBridgeOrderedMoments μ γ (-v) a s y x →
            HeatBridgeOrderedMoments μ γ
              (fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1) a s y x →
            c / Real.sqrt s * (a / s) ^ ell ≤ finitePointSourceKilledHeatKernel v a s y x) := by
  obtain ⟨B, hB, F, hF, hconv, hFB, ell, hell, hNorm, hk⟩ :=
    exists_pointSourceProfile_two_sided_compact_kernel hd hd'
  refine ⟨B, hB, F, hF, hFB, ell, hell, hNorm, fun R => ?_⟩
  obtain ⟨c, hc, _, _, hl⟩ := pointSourcePhysicalStationaryKernel_two_sided_compact hk (max R 1)
  refine ⟨c, hc, ?_⟩
  intro q hq v hv a s y x ha _ hs hy hx μ _ γ hγ hfinite hstat
  have ha' := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le ha
  have has : a < s := by linarith
  have hroot : q⁻¹ ≤ Real.sqrt a := by
    have hsquare : (q⁻¹) ^ 2 ≤ (Real.sqrt a) ^ 2 := by
      rwa [inv_pow, Real.sq_sqrt ha'.le]
    nlinarith [inv_pos.mpr hq, Real.sqrt_nonneg a]
  have hy' : |y| ≤ max R 1 * Real.sqrt a := calc
    _ ≤ Real.sqrt a := hy.trans hroot
    _ ≤ _ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_right R (1 : ℝ)) (Real.sqrt_nonneg a)
  have hx' := hx.trans (mul_le_mul_of_nonneg_right (le_max_left R (1 : ℝ)) (Real.sqrt_nonneg s))
  exact (hl ha' hs hy' hx').1.trans
    (pointSourcePhysicalStationaryKernel_le_finite_of_bridgeMoments
      μ γ hγ hF hFB hconv hq.le ha' has hv hfinite hstat)

end SBM
