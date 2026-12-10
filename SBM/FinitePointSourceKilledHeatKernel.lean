import SBM.NonstationaryPointMassBridgeSeries
import SBM.InfinitePointSourceRestart

open MeasureTheory Set
open scoped Nat

namespace SBM

/-- Point-mass propagation with killing by the actual finite-strength
absorption profile. The defining series is used on strictly positive
initial times, where the killing is bounded by the free heat envelope. -/
noncomputable def finitePointSourceKilledHeatKernel (v : ℝ × ℝ → ℝ)
    (a s y x : ℝ) : ℝ :=
  pointMassHeatSeries (-v) a y s x

private theorem finitePointSource_killing_bound {q a : ℝ} {v : ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (ha : 0 < a) (hv : IsPointSourceLimit q 0 v) :
    ∀ r > a, ∀ z, |(-v) (r, z)| ≤ q * heatKernel a 0 := by
  intro r hr z
  have hr₀ := ha.trans hr
  obtain ⟨h₀, h₁⟩ := hv.2.1 r hr₀ z
  simp only [Pi.neg_apply, abs_neg, abs_of_nonneg h₀]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    ((heatKernel_le_at_zero hr₀ _).trans (heatKernel_zero_antitone ha hr.le)) hq)

theorem measurable_finitePointSourceKilledHeatKernel {q a : ℝ} {v : ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (ha : 0 < a) (hv : IsPointSourceLimit q 0 v) (y : ℝ) :
    Measurable (fun p : ℝ × ℝ => finitePointSourceKilledHeatKernel v a p.1 y p.2) :=
  measurable_pointMassHeatSeries hv.1.neg (mul_nonneg hq (heatKernel_nonneg _ _))
    (finitePointSource_killing_bound hq ha hv)

theorem finitePointSourceKilledHeatKernel_mild {q a s : ℝ} {v : ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (ha : 0 < a) (has : a < s) (hv : IsPointSourceLimit q 0 v) (y x : ℝ) :
    finitePointSourceKilledHeatKernel v a s y x = heatKernel (s - a) (x - y) +
      heatDuhamel (fun p => -(v p * finitePointSourceKilledHeatKernel v a p.1 y p.2)) a s x := by
  simpa only [finitePointSourceKilledHeatKernel, Pi.neg_apply, neg_mul] using
    pointMassHeatSeries_mild hv.1.neg (y := y) (T := s) (mul_nonneg hq (heatKernel_nonneg a 0))
      (fun r hr => finitePointSource_killing_bound hq ha hv r hr.1) ⟨has, le_rfl⟩ x

/-- Pointwise uniqueness of the finite-potential kernel in the heat
envelope on each bounded slab based at a positive time. -/
theorem eq_finitePointSourceKilledHeatKernel_of_mild {q a T y C : ℝ}
    {v u : ℝ × ℝ → ℝ} (hq : 0 ≤ q) (ha : 0 < a) (hv : IsPointSourceLimit q 0 v)
    (hu : Measurable u)
    (hU : ∀ s ∈ Ioc a T, ∀ x, |u (s, x)| ≤ C * heatKernel (s - a) (x - y))
    (hEq : ∀ s ∈ Ioc a T, ∀ x, u (s, x) = heatKernel (s - a) (x - y) +
      heatDuhamel (fun p => -(v p * u p)) a s x) :
    ∀ s ∈ Ioc a T, ∀ x, u (s, x) = finitePointSourceKilledHeatKernel v a s y x := by
  let K (p : ℝ × ℝ) := finitePointSourceKilledHeatKernel v a p.1 y p.2
  let w := u - K
  let A := -v
  let B := q * heatKernel a 0
  let E := Real.exp (B * (T - a))
  have hB : 0 ≤ B := mul_nonneg hq (heatKernel_nonneg _ _)
  have hA : Measurable A := hv.1.neg
  have hK : Measurable K := measurable_finitePointSourceKilledHeatKernel hq ha hv y
  have hAb : ∀ r > a, ∀ z, |A (r, z)| ≤ B := finitePointSource_killing_bound hq ha hv
  have hKb (r : ℝ) (hr : r ∈ Ioc a T) (z : ℝ) :
      |K (r, z)| ≤ E * heatKernel (r - a) (z - y) := by
    apply (abs_pointMassHeatSeries_le hA hB (fun t ht => hAb t ht.1) hr z).trans
    apply mul_le_mul_of_nonneg_right _ (heatKernel_nonneg _ _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) hB)
  have hw (r : ℝ) (hr : r ∈ Ioc a T) (z : ℝ) :
      |w (r, z)| ≤ (C + E) * heatKernel (r - a) (z - y) := by
    exact (abs_sub _ _).trans (by simpa only [add_mul] using add_le_add (hU r hr z) (hKb r hr z))
  have hwEq (s : ℝ) (hs : s ∈ Ioc a T) (x : ℝ) :
      w (s, x) = heatDuhamel (fun p => A p * w p) a s x := by
    have envelope {f : ℝ × ℝ → ℝ} (hf : Measurable f) {D : ℝ}
        (hD : ∀ r ∈ Ioc a T, ∀ z, |f (r, z)| ≤ D * heatKernel (r - a) (z - y)) :=
      pointMassHeat_source_integrable (hA.mul hf) (a := a) (s := s)
        (b := fun _ => B * D) (integrableOn_const (by simp))
        (fun r hr z => by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hAb r hr.1 z) (hD r ⟨hr.1, hr.2.le.trans hs.2⟩ z) (abs_nonneg _) hB) x
    obtain ⟨hi, ht, _⟩ := envelope hu hU
    obtain ⟨hj, hv', _⟩ := envelope hK hKb
    have heq : heatDuhamel (fun p => A p * w p) a s x =
        heatDuhamel (fun p => A p * u p) a s x - heatDuhamel (fun p => A p * K p) a s x := by
      unfold heatDuhamel
      rw [← integral_sub ht hv']
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp only [heatFlow, if_pos (sub_pos.mpr hr.2)]
      rw [← integral_sub ((hi r hr).1) ((hj r hr).1)]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by simp only [w, Pi.sub_apply, mul_sub]
    rw [heq]
    change u (s, x) - K (s, x) = _
    rw [hEq s hs, show K (s, x) = _ from finitePointSourceKilledHeatKernel_mild hq ha hs.1 hv y x]
    simp only [A, Pi.neg_apply, neg_mul]
    ring
  intro s hs x
  exact sub_eq_zero.mp (pointMassHeat_zero_of_homogeneous_mild hA (hu.sub hK)
    hB (fun r hr => hAb r hr.1) hw hwEq s hs x)

theorem finitePointSourceKilledHeatKernel_eq_bridgeSeries (v : ℝ × ℝ → ℝ)
    {a s : ℝ} (has : a < s) (y x : ℝ) :
    finitePointSourceKilledHeatKernel v a s y x =
      heatKernel (s - a) (x - y) * ∑' n, pointMassHeatBridgeTerm (-v) a y n s x :=
  pointMassHeatSeries_eq_bridgeSeries (-v) has y x

/-- The bridge-series identification with a probability law whose integrated
ordered moments agree with the finite-dimensional Gaussian insertions.
The moment condition is the stochastic input at this interface. -/
theorem pointMassHeatSeries_eq_pathWeight_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℝ × ℝ → ℝ)
    {a s : ℝ} (has : a < s) (y x : ℝ) {C : Ω → ℝ} (hC : Measurable C)
    {M : ℝ} (hBound : ∀ ω, |C ω| ≤ M)
    (hMoment : ∀ n : ℕ, (∫ ω, (C ω) ^ n / (n ! : ℝ) ∂μ) =
      pointMassHeatBridgeTerm A a y n s x) :
    pointMassHeatSeries A a y s x =
      heatKernel (s - a) (x - y) * ∫ ω, Real.exp (C ω) ∂μ := by
  let f (n : ℕ) (ω : Ω) : ℝ := C ω ^ n / (n ! : ℝ)
  have hnorm (n : ℕ) (ω : Ω) : ‖f n ω‖ ≤ M ^ n / (n ! : ℝ) := by
    simp only [f, Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hBound ω) _) (by positivity)
  have hi (n : ℕ) : Integrable (f n) μ :=
    (integrable_const (M ^ n / (n ! : ℝ))).mono'
      ((hC.pow_const n).div_const _).aestronglyMeasurable (ae_of_all _ (hnorm n))
  have hh : Summable (fun n => ∫ ω, ‖f n ω‖ ∂μ) :=
    (Real.summable_pow_div_factorial M).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
        simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
          integral_mono (hi n).norm (integrable_const _) (hnorm n))
  rw [pointMassHeatSeries_eq_bridgeSeries _ has]
  congr 1
  simp_rw [← hMoment]
  rw [integral_tsum_of_summable_integral_norm hi hh]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simpa only [f, Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp ℝ (C ω)).tsum_eq

end SBM
