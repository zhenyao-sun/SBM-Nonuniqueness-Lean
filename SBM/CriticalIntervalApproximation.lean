import SBM.CriticalWeightedEntropyTest
import SBM.KilledHeatComparison
import SBM.HeatKernelEstimates

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

private theorem abs_eq_one_ae_ne : ∀ᵐ x : ℝ ∂volume, |x| ≠ 1 := by
  have hne (a : ℝ) : ∀ᵐ x ∂volume, x ≠ a := by
    rw [ae_iff]
    simpa only [not_not] using (measure_singleton a : volume ({a} : Set ℝ) = 0)
  filter_upwards [hne 1, hne (-1)] with x hp hn he
  rcases le_or_gt 0 x with h | h
  · exact hp ((abs_of_nonneg h).symm.trans he)
  · rw [abs_of_neg h] at he
    exact hn (by linarith)

/-- Pointwise positive-time convergence of bounded absorption
solutions follows from dominated almost-everywhere convergence of
their terminal data. -/
theorem tendsto_quadraticAbsorption_of_terminal_ae
    {q T t : ℝ} (hq : 0 < q) (ht : 0 < t) (htT : t ≤ T)
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (hfm : ∀ n, Measurable (f n)) (hgm : Measurable g)
    (hgi : Integrable g) (hgB : ∀ y, g y ∈ Icc 0 q)
    (hfB : ∀ n y, 0 ≤ f n y ∧ f n y ≤ g y)
    (hLim : ∀ᵐ y : ℝ ∂volume, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (U : ℕ → ℝ × ℝ → ℝ) (V : ℝ × ℝ → ℝ)
    (hU : ∀ n, Measurable (U n) ∧ ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      U n p ∈ Icc 0 q ∧ U n p = quadraticAbsorptionMap (f n) (U n) 0 p.1 p.2)
    (hVm : Measurable V) (hV : ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
      V p ∈ Icc 0 q ∧ V p = quadraticAbsorptionMap g V 0 p.1 p.2)
    (x : ℝ) : Tendsto (fun n => U n (t, x)) atTop (𝓝 (V (t, x))) := by
  have hAbs (n : ℕ) := abs_quadraticAbsorption_sub_le_heatFlow (hfm n) hgm
    (hU n).1 hVm (ht.le.trans htT) hq
    (fun y => (abs_of_nonneg (hfB n y).1).trans_le ((hfB n y).2.trans (hgB y).2))
    (fun y => (abs_of_nonneg (hgB y).1).trans_le (hgB y).2)
    (fun p hp => ((hU n).2 p hp).1) (fun p hp => (hV p hp).1)
    (fun p hp => ((hU n).2 p hp).2) (fun p hp => (hV p hp).2)
    t ⟨ht.le, htT⟩ x
  have hHeat : Tendsto (fun n => heatFlow (fun y => |f n y - g y|) t x) atTop (𝓝 0) := by
    simp_rw [heatFlow, if_pos ht]
    have hKm : Measurable (fun y : ℝ => heatKernel t (x - y)) :=
      ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).measurable
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (f := fun _ : ℝ => (0 : ℝ))
        (F := fun n y => heatKernel t (x - y) * |f n y - g y|)
        (fun y => heatKernel t 0 * g y)
        (fun n => (hKm.mul (((hfm n).sub hgm).abs)).aestronglyMeasurable)
        (hgi.const_mul _)
        (fun n => ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _)),
            abs_of_nonpos (sub_nonpos.mpr (hfB n y).2), neg_sub]
          exact mul_le_mul (heatKernel_le_at_zero ht _) (sub_le_self _ (hfB n y).1)
            (sub_nonneg.mpr (hfB n y).2) (heatKernel_nonneg _ _))
        (hLim.mono fun y hy => by
          have hh := (hy.sub (tendsto_const_nhds (x := g y))).abs.const_mul (heatKernel t (x - y))
          simpa only [sub_self, abs_zero, mul_zero] using hh)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
    simpa only [Real.dist_eq, sub_zero] using hAbs n) hHeat

set_option maxHeartbeats 850000 in
/-- Smooth data from below approximate the interval potential in its
terminal pairing. At strictly positive times the same approximation
converges pointwise for any bounded mild solutions with these data. -/
theorem exists_critical_interval_absorption_approximation {q : ℝ} (hq : 0 < q) :
    let χ := (Icc (-1 : ℝ) 1).indicator (fun _ => q)
    ∃ ρ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (ρ n) ∧ HasCompactSupport (ρ n) ∧
        (∀ x, ρ n x ∈ Icc 0 q) ∧ (∫ x, ρ n x) ≤ 2 * q) ∧
      (∀ᵐ x : ℝ ∂volume, Tendsto (fun n => ρ n x) atTop (𝓝 (χ x))) ∧
      ∀ {T s : ℝ} (_hs : 0 < s) (_hsT : s ≤ T)
        (V : ℕ → ℝ × ℝ → ℝ) (Vlim : ℝ × ℝ → ℝ),
        (∀ n, Measurable (V n) ∧ ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
          V n p ∈ Icc 0 q ∧ V n p = quadraticAbsorptionMap (ρ n) (V n) 0 p.1 p.2) →
        Measurable Vlim →
        (∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
          Vlim p ∈ Icc 0 q ∧ Vlim p = quadraticAbsorptionMap χ Vlim 0 p.1 p.2) →
        ∀ x, Tendsto (fun n => V n (s, x)) atTop (𝓝 (Vlim (s, x))) := by
  intro χ
  obtain ⟨f, hf, hfLimit⟩ := exists_critical_interval_smoothTests
  let J := Icc (-1 : ℝ) 1
  let ρ (n : ℕ) (x : ℝ) := q * f n x
  have hχ₀ (x : ℝ) : 0 ≤ χ x := by
    change 0 ≤ J.indicator (fun _ => q) x
    by_cases hx : x ∈ J <;> simp [hx, hq.le]
  have hχq (x : ℝ) : χ x ≤ q := by
    change J.indicator (fun _ => q) x ≤ q
    by_cases hx : x ∈ J <;> simp [hx, hq.le]
  have hχm : Measurable χ := measurable_const.indicator measurableSet_Icc
  have hχI : Integrable χ := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := q) measure_Icc_lt_top.ne)
  have hρ₀ (n : ℕ) (x : ℝ) : 0 ≤ ρ n x := mul_nonneg hq.le ((hf n).2 x).1
  have hρq (n : ℕ) (x : ℝ) : ρ n x ≤ χ x := by
    change q * f n x ≤ J.indicator (fun _ => q) x
    have h := mul_le_mul_of_nonneg_left ((hf n).2 x).2 hq.le
    by_cases hx : x ∈ J <;> simpa [J, hx] using h
  have hρm (n : ℕ) : Measurable (ρ n) := ((hf n).1.continuous.measurable).const_mul _
  have hρI (n : ℕ) : Integrable (ρ n) :=
    hχI.mono' (hρm n).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hρ₀ n x)]
      exact hρq n x)
  have hρlim : ∀ᵐ x : ℝ ∂volume, Tendsto (fun n => ρ n x) atTop (𝓝 (χ x)) := by
    filter_upwards [abs_eq_one_ae_ne] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfLimit x hx] with n hn
    change J.indicator (fun _ => q) x = q * f n x
    by_cases hm : x ∈ J <;> simp [J, hm] at hn ⊢ <;> simp [hn]
  refine ⟨ρ, fun n => ⟨ContDiff.mul contDiff_const ((hf n).1), ?_, fun x => ⟨hρ₀ n x, (hρq n x).trans (hχq x)⟩, ?_⟩,
    hρlim, ?_⟩
  · apply HasCompactSupport.intro' (K := J) isCompact_Icc isClosed_Icc
    intro x hx
    exact le_antisymm ((hρq n x).trans_eq (indicator_of_notMem hx _)) (hρ₀ n x)
  · refine (integral_mono (hρI n) hχI (hρq n)).trans_eq ?_
    rw [show χ = J.indicator (fun _ => q) from rfl, integral_indicator measurableSet_Icc, setIntegral_const]
    norm_num [measureReal_def, Real.volume_Icc, mul_comm]
  · intro T s hs hsT V Vlim hV hVlimm hVlim x
    exact tendsto_quadraticAbsorption_of_terminal_ae hq hs hsT ρ χ hρm hχm hχI
      (fun y => ⟨hχ₀ y, hχq y⟩) (fun n y => ⟨hρ₀ n y, hρq n y⟩) hρlim
      V Vlim hV hVlimm hVlim x

end SBM
