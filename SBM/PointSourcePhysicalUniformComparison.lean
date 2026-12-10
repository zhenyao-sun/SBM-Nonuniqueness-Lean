import SBM.PointSourcePhysicalCompactLowerTransfer
import SBM.PointSourceSpectralLogPotential

open MeasureTheory Set
open scoped NNReal

namespace SBM

private theorem integral_logPotential_scalar {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (B : ℝ) :
    (∫ r in a..s, B / r) = B * (Real.log s - Real.log a) := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv, Real.log_div (ha.trans_le has).ne' ha.ne']
  rw [uIcc_of_le has]
  exact fun h => ha.not_ge h.1

private theorem integrable_logPotential_bounded {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {γ : ℝ → ℝ} (hγ : Measurable γ) {a s M : ℝ} (has : a ≤ s)
    (hb : ∀ r ∈ Ioc a s, ∀ z, |A (r, z)| ≤ M) :
    IntervalIntegrable (fun r => A (r, γ r)) volume a s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
  exact (integrableOn_const (C := M) (by simp)).mono'
    (hA.comp (measurable_id.prodMk hγ)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
      simpa only [Real.norm_eq_abs] using hb r hr _)

/-- Uniform physical kernel comparison after the inverse-square time.
The exact profile is the one with the principal norm decay. The
ordered-moment realization is the separate input for the path laws. -/
theorem exists_finitePointSourceKilledHeatKernel_uniform_comparison_of_bridgeMoments
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) (Ω : Type*) [MeasurableSpace Ω] :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∃ C > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {a s y x : ℝ}, (q ^ 2)⁻¹ ≤ a → a < s →
          ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], ∀ γ : Ω → ℝ → ℝ,
            (∀ ω, Measurable (γ ω)) →
            HeatBridgeOrderedMoments μ γ (-v) a s y x →
            HeatBridgeOrderedMoments μ γ (fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1) a s y x →
            finitePointSourceKilledHeatKernel v a s y x ∈
              Icc (pointSourcePhysicalStationaryKernel F B a s y x)
                (C * pointSourcePhysicalStationaryKernel F B a s y x) := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hn, H, _, hG⟩ :=
    exists_pointSourceProfile_uniformLogPotential hd hd'
  refine ⟨B, hB, F, hF, hFB, ell, hell, hn, Real.exp H, Real.exp_pos _, ?_⟩
  intro q hq v hv a s y x ha has μ _ γ hγ hfinite hstat
  have ha₀ := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le ha
  obtain ⟨M, hM⟩ := hfinite.bounded_cost
  obtain ⟨N, hN⟩ := hstat.bounded_cost
  let K := heatKernel (s - a) (x - y)
  let e := -(B * (Real.log s - Real.log a))
  let j (ω : Ω) := ∫ r in a..s, (B - F (γ ω r / Real.sqrt r)) / r
  let k (ω : Ω) := ∫ r in a..s, (-v) (r, γ ω r)
  have hkFinite : finitePointSourceKilledHeatKernel v a s y x = K * ∫ ω, Real.exp (k ω) ∂μ :=
    pointMassHeatSeries_eq_pathWeight_of_moments μ _ has y x hfinite.measurable_cost hM hfinite.moment
  have hkStat : pointSourcePhysicalStationaryKernel F B a s y x =
      K * ∫ ω, Real.exp (e + j ω) ∂μ := by
    rw [pointSourcePhysicalStationaryKernel_eq_dampedSeries F ha₀ has,
      pointMassHeatSeries_eq_pathWeight_of_moments μ _ has y x hstat.measurable_cost hN hstat.moment]
    change Real.exp e * (K * ∫ ω, Real.exp (j ω) ∂μ) = _
    simp_rw [Real.exp_add, integral_const_mul]
    ring
  have hInts : Integrable (fun ω => Real.exp (k ω)) μ ∧
      Integrable (fun ω => Real.exp (e + j ω)) μ := by
    constructor
    · refine (integrable_const (Real.exp M)).mono' hfinite.measurable_cost.exp.aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM ω))
    · refine (integrable_const (Real.exp (e + N))).mono'
        ((measurable_const.add hstat.measurable_cost).exp.aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (add_le_add_left ((le_abs_self _).trans (hN ω)) _)
  have hcost (ω : Ω) : k ω - (e + j ω) ∈ Icc 0 H := by
    let pot (r : ℝ) := v (r, γ ω r)
    let infPot (r : ℝ) := infinitePointSource F (r, γ ω r)
    have hi : IntervalIntegrable infPot volume a s := by
      apply integrable_logPotential_bounded
        (A := infinitePointSource F) (by unfold infinitePointSource; fun_prop) (hγ ω) has.le (M := B / a)
      intro r hr z
      have hr₀ := ha₀.trans hr.1
      change |F (z / Real.sqrt r) / r| ≤ B / a
      rw [abs_of_nonneg (div_nonneg (hFB _).1 hr₀.le)]
      exact (div_le_div_of_nonneg_right (hFB _).2 hr₀.le).trans
        (div_le_div_of_nonneg_left hB.le ha₀ hr.1.le)
    have hg := hG q hq hv ha has.le (hγ ω)
    change IntervalIntegrable (infPot - pot) volume a s ∧
      (∫ r in a..s, (infPot - pot) r) ∈ Icc 0 H at hg
    have hp : IntervalIntegrable pot volume a s := by
      have h := hi.sub hg.1
      convert h using 1
      ext r
      simp
    have hBint : IntervalIntegrable (fun r => B / r) volume a s := by
      have hc : ContinuousOn (fun r : ℝ => B / r) (Icc a s) :=
        continuousOn_const.div continuousOn_id (fun _ hr => (ha₀.trans_le hr.1).ne')
      exact hc.intervalIntegrable_of_Icc has.le
    have hj : j ω = B * (Real.log s - Real.log a) - ∫ r in a..s, infPot r := by
      change (∫ r in a..s, (B - F (γ ω r / Real.sqrt r)) / r) = _
      simp_rw [sub_div]
      exact (intervalIntegral.integral_sub hBint hi).trans (by rw [integral_logPotential_scalar ha₀ has.le])
    have hk : k ω = -(∫ r in a..s, pot r) := intervalIntegral.integral_neg
    rw [hj, hk]
    have heq : -(∫ r in a..s, pot r) -
        (e + (B * (Real.log s - Real.log a) - ∫ r in a..s, infPot r)) =
        (∫ r in a..s, infPot r) - (∫ r in a..s, pot r) := by dsimp [e]; ring
    rw [heq, ← intervalIntegral.integral_sub hi hp]
    exact hg.2
  rw [hkFinite, hkStat]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
    exact integral_mono hInts.2 hInts.1 (fun ω => Real.exp_le_exp.mpr (sub_nonneg.mp (hcost ω).1))
  · rw [mul_left_comm (Real.exp H) K]
    apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
    rw [← integral_const_mul]
    refine integral_mono hInts.1 (hInts.2.const_mul _) fun ω => ?_
    dsimp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(hcost ω).2])

end SBM
