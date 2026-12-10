import SBM.PointSourceMild
import SBM.ZeroTimePointMassHeatSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Set Filter
open scoped Topology Nat

namespace SBM.SelectionPointStrength

open SBM

private theorem heatKernel_zero_as_invSqrt {s : ℝ} (hs : 0 < s) :
    heatKernel s 0 = (Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt s := by
  rw [heatKernel, if_pos hs, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
    mul_one, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv_rev, div_eq_mul_inv, mul_comm]

private theorem heatDuhamel_combination {f g : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {s y c d : ℝ} {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IntegrableOn b₁ (Ioo 0 s)) (hb₂ : IntegrableOn b₂ (Ioo 0 s))
    (h₁ : ∀ r ∈ Ioo 0 s, ∀ z, |f (r, z)| ≤ b₁ r * heatKernel (r - 0) (z - y))
    (h₂ : ∀ r ∈ Ioo 0 s, ∀ z, |g (r, z)| ≤ b₂ r * heatKernel (r - 0) (z - y))
    (x : ℝ) :
    heatDuhamel (fun p => c * f p + d * g p) 0 s x =
      c * heatDuhamel f 0 s x + d * heatDuhamel g 0 s x := by
  obtain ⟨hi₁, ht₁, _⟩ := pointMassHeat_source_integrable hf hb₁ h₁ x
  obtain ⟨hi₂, ht₂, _⟩ := pointMassHeat_source_integrable hg hb₂ h₂ x
  unfold heatDuhamel
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ht₁.const_mul c) (ht₂.const_mul d)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [heatFlow, if_pos (sub_pos.mpr hr.2)]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi₁ r hr).1.const_mul c) ((hi₂ r hr).1.const_mul d)]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

private theorem point_profile_heat_bounds {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hq : 0 ≤ q) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |u (r,z)| ≤ q * heatKernel r (z-y) ∧
    |u (r,z)| ≤ (q * (Real.sqrt (2 * Real.pi))⁻¹) / Real.sqrt r := by
  obtain ⟨h₀, h₁⟩ := hu.2.1 r hr z
  rw [abs_of_nonneg h₀]
  refine ⟨h₁, h₁.trans ?_⟩
  rw [mul_div_assoc, ← heatKernel_zero_as_invSqrt hr]
  exact mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq

private theorem pointMassHeatSeries_zero_abs_le {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAb : ∀ r > 0, ∀ z, |A (r,z)| ≤ B / Real.sqrt r)
    {r : ℝ} (hr : 0 < r) (y z : ℝ) :
    |pointMassHeatSeries A 0 y r z| ≤ Real.exp (2 * B * Real.sqrt r) * heatKernel r (z-y) := by
  let c := fun n : ℕ => (2*B*Real.sqrt r)^n / (n ! : ℝ) * heatKernel r (z-y)
  have hc : HasSum c (Real.exp (2*B*Real.sqrt r) * heatKernel r (z-y)) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp ℝ (2*B*Real.sqrt r)).mul_right (heatKernel r (z-y))
  have hb (n : ℕ) : ‖pointMassHeatTerm A 0 y n r z‖ ≤ c n := by
    simpa only [c, Real.norm_eq_abs] using abs_pointMassHeatTerm_zero_time_le hA hB hAb n hr y z
  have hsum : Summable (fun n => ‖pointMassHeatTerm A 0 y n r z‖) :=
    hc.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  rw [pointMassHeatSeries, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hb hc.summable).trans_eq hc.tsum_eq)

private theorem pointMassHeatTerm_zero_measurable {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    (y : ℝ) (n : ℕ) : Measurable (fun p : ℝ × ℝ => pointMassHeatTerm A 0 y n p.1 p.2) := by
  induction n with
  | zero =>
    change Measurable (fun p : ℝ × ℝ => heatKernel (p.1 - 0) (p.2-y))
    unfold heatKernel
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.sub_const 0))
      (by fun_prop) measurable_const
  | succ n ih => exact measurable_heatDuhamel (hA.mul ih) 0

private theorem pointMassHeatSeries_zero_measurable {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAb : ∀ r > 0, ∀ z, |A (r,z)| ≤ B / Real.sqrt r)
    (y : ℝ) : Measurable (fun p : ℝ × ℝ => pointMassHeatSeries A 0 y p.1 p.2) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : ℝ × ℝ) => ∑ k ∈ Finset.range n, pointMassHeatTerm A 0 y k p.1 p.2)
    (fun _ => Finset.measurable_sum _ (fun k _ => pointMassHeatTerm_zero_measurable hA y k)) ?_
  refine tendsto_pi_nhds.2 fun p => ?_
  by_cases hp : 0 < p.1
  · have hsum : Summable (fun n => pointMassHeatTerm A 0 y n p.1 p.2) :=
      ((Real.summable_pow_div_factorial (2 * B * Real.sqrt p.1)).mul_right
        (heatKernel p.1 (p.2-y))).of_norm_bounded fun n => by
          simpa only [Real.norm_eq_abs] using abs_pointMassHeatTerm_zero_time_le hA hB hAb n hp y p.2
    exact hsum.hasSum.tendsto_sum_nat
  · have hz (n : ℕ) : pointMassHeatTerm A 0 y n p.1 p.2 = 0 := by
      cases n with
      | zero => simp [pointMassHeatTerm, heatKernel, hp]
      | succ n => simp [pointMassHeatTerm, heatDuhamel, Ioo_eq_empty hp]
    simp only [pointMassHeatSeries, hz, Finset.sum_const_zero, tsum_zero]
    exact tendsto_const_nhds

private theorem point_profile_square_bound {k y : ℝ} {U : ℝ × ℝ → ℝ}
    (hk : 0 ≤ k) (hU : IsPointSourceLimit k y U)
    (r : ℝ) (hr : 0 < r) (z : ℝ) :
      |U (r,z)^2| ≤ (k * (k * (Real.sqrt (2 * Real.pi))⁻¹) / Real.sqrt r) *
        heatKernel (r-0) (z-y) := by
  obtain ⟨h₁,h₂⟩ := point_profile_heat_bounds hU hk hr z
  rw [abs_pow, pow_two, sub_zero]
  exact (mul_le_mul h₂ h₁ (abs_nonneg _) (div_nonneg (by positivity)
      (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Subtract the two physical nonlinear mild equations. Their quadratic
terms factor as the midpoint potential times the strength difference. -/
theorem pointSource_strength_quotient_mild {q Q y : ℝ} {u v : ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hne : Q ≠ q)
    (hu : IsPointSourceLimit q y u) (hv : IsPointSourceLimit Q y v)
    {r : ℝ} (hr : 0 < r) (z : ℝ) :
    (v (r,z) - u (r,z)) / (Q-q) = heatKernel r (z-y) +
      heatDuhamel (fun p => -((v p + u p) / 2) * ((v p - u p) / (Q - q))) 0 r z := by
  let A := fun p => -((v p + u p) / 2)
  let a := fun p => (v p-u p) / (Q-q)
  change a (r,z) = heatKernel r (z-y) + heatDuhamel (fun p => A p * a p) 0 r z
  have hden : Q-q ≠ 0 := sub_ne_zero.mpr hne
  have hlin := heatDuhamel_combination (hv.1.pow_const 2) (hu.1.pow_const 2)
    (s := r) (y := y) (c := -1 / (2 * (Q-q))) (d := 1 / (2 * (Q-q)))
    ((integrableOn_invSqrt_pos hr.le).const_mul (Q * (Q * (Real.sqrt (2 * Real.pi))⁻¹)))
    ((integrableOn_invSqrt_pos hr.le).const_mul (q * (q * (Real.sqrt (2 * Real.pi))⁻¹)))
    (fun l hl b => by simpa only [div_eq_mul_inv] using point_profile_square_bound hQ hv l hl.1 b)
    (fun l hl b => by simpa only [div_eq_mul_inv] using point_profile_square_bound hq hu l hl.1 b) z
  have he : (fun p => A p * a p) = (fun p =>
      (-1 / (2 * (Q-q))) * v p ^ 2 + (1 / (2 * (Q-q))) * u p ^ 2) := by
    ext p
    dsimp [A, a]
    field_simp
    ring
  rw [he, hlin]
  dsimp [a]
  rw [hv.mild hQ hr z, hu.mild hq hr z]
  field_simp
  ring

/-- The finite strength quotient for the actual Gaussian-regularized
single-atom profiles is exactly the physical, zero-start point-mass
kernel for the midpoint potential. This uses both nonlinear mild
equations and uniqueness of the resulting homogeneous heat equation. -/
theorem pointSource_strength_quotient {q Q y : ℝ} {u v : ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hne : Q ≠ q)
    (hu : IsPointSourceLimit q y u) (hv : IsPointSourceLimit Q y v)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (v (s,x) - u (s,x)) / (Q-q) =
      finitePointSourceKilledHeatKernel (fun p => (v p + u p) / 2) 0 s y x := by
  let A := fun p => -((v p + u p) / 2)
  let a := fun p => (v p-u p) / (Q-q)
  let B := (Q+q) * (Real.sqrt (2 * Real.pi))⁻¹ / 2
  let C := |(Q-q)⁻¹| * (Q+q)
  let H := fun p : ℝ × ℝ => pointMassHeatSeries A 0 y p.1 p.2
  let w := fun p => a p - H p
  have hqQ : 0 ≤ Q+q := add_nonneg hQ hq
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) hqQ
  have hA : Measurable A := ((hv.1.add hu.1).div_const 2).neg
  have ha : Measurable a := (hv.1.sub hu.1).div_const _
  have hAb (r : ℝ) (hr : 0 < r) (z : ℝ) : |A (r,z)| ≤ B / Real.sqrt r := by
    dsimp [A, B]
    rw [abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb := (abs_add_le (v (r,z)) (u (r,z))).trans
      (add_le_add (point_profile_heat_bounds hv hQ hr z).2 (point_profile_heat_bounds hu hq hr z).2)
    exact (div_le_div_of_nonneg_right hb (by norm_num)).trans_eq (by ring)
  have hab (r : ℝ) (hr : 0 < r) (z : ℝ) : |a (r,z)| ≤ C * heatKernel r (z-y) := by
    dsimp [a, C]
    rw [div_eq_mul_inv, abs_mul, mul_comm _ |(Q-q)⁻¹|, mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (point_profile_heat_bounds hv hQ hr z).1
        (point_profile_heat_bounds hu hq hr z).1)) (abs_nonneg _)
  have hglobal (r : ℝ) (hr : r ∈ Ioc 0 s) (z : ℝ) :
      |H (r,z)| ≤ Real.exp (2*B*Real.sqrt s) * heatKernel r (z-y) :=
    (pointMassHeatSeries_zero_abs_le hA hB hAb hr.1 y z).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2)
        (mul_nonneg zero_le_two hB))) (heatKernel_nonneg _ _))
  have hH : Measurable H := pointMassHeatSeries_zero_measurable hA hB hAb y
  have haEq (r : ℝ) (hr : 0 < r) (z : ℝ) :
      a (r,z) = heatKernel r (z-y) + heatDuhamel (fun p => A p * a p) 0 r z :=
    pointSource_strength_quotient_mild hq hQ hne hu hv hr z
  have hwBound (r : ℝ) (hr : r ∈ Ioc 0 s) (z : ℝ) :
      |w (r,z)| ≤ (C + Real.exp (2*B*Real.sqrt s)) * heatKernel r (z-y) :=
    (abs_sub _ _).trans (by rw [add_mul]; exact add_le_add (hab r hr.1 z) (hglobal r hr z))
  have hwEq (r : ℝ) (hr : r ∈ Ioc 0 s) (z : ℝ) :
      w (r,z) = heatDuhamel (fun p => A p * w p) 0 r z := by
    let L := Real.exp (2*B*Real.sqrt s)
    have hlin := heatDuhamel_combination (hA.mul ha) (hA.mul hH)
      (s := r) (y := y) (c := 1) (d := -1)
      ((integrableOn_invSqrt_pos hr.1.le).const_mul (B*C))
      ((integrableOn_invSqrt_pos hr.1.le).const_mul (B*L))
      (fun l hl b => by
        rw [abs_mul, sub_zero]
        exact (mul_le_mul (hAb l hl.1 b) (hab l hl.1 b) (abs_nonneg _)
          (div_nonneg hB (Real.sqrt_nonneg _))).trans_eq (by ring))
      (fun l hl b => by
        rw [abs_mul, sub_zero]
        exact (mul_le_mul (hAb l hl.1 b) (hglobal l ⟨hl.1, hl.2.le.trans hr.2⟩ b)
          (abs_nonneg _) (div_nonneg hB (Real.sqrt_nonneg _))).trans_eq (by dsimp [L]; ring)) z
    have he : (fun p => A p * w p) =
        (fun p => 1 * (A p * a p) + (-1) * (A p * H p)) := by
      ext p
      dsimp only [w]
      ring
    have hHm := pointMassHeatSeries_zero_time_mild hA hB hAb hr.1 y z
    change H (r,z) = _ at hHm
    rw [he, hlin]
    change a (r,z) - H (r,z) = _
    rw [haEq r hr.1 z, hHm]
    ring
  have hz := pointMassHeat_zero_time_zero_of_homogeneous_mild hA (ha.sub hH)
    hB hAb hwBound hwEq s ⟨hs, le_rfl⟩ x
  exact sub_eq_zero.mp hz


/-- The finite first quotient has exactly the free Gaussian bound
used for the perturbed source in the mixed Duhamel derivative. -/
theorem pointSource_strength_quotient_mem_Icc {q Q y : ℝ} {u v : ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hne : Q ≠ q)
    (hu : IsPointSourceLimit q y u) (hv : IsPointSourceLimit Q y v)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (v (s,x) - u (s,x)) / (Q-q) ∈ Icc 0 (heatKernel s (x-y)) := by
  let a := fun p => (v p - u p) / (Q - q)
  have ha (r : ℝ) (hr : 0 < r) (z : ℝ) : 0 ≤ a (r,z) := by
    rcases le_total q Q with h | h
    · exact div_nonneg (sub_nonneg.mpr (hu.le_of_strength_le hv hq h hr z)) (sub_nonneg.mpr h)
    · change 0 ≤ (v (r,z) - u (r,z)) / (Q-q)
      rw [div_eq_mul_inv]
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hv.le_of_strength_le hu hQ h hr z)) (inv_nonpos.mpr (sub_nonpos.mpr h))
  refine ⟨ha s hs x, ?_⟩
  rw [pointSource_strength_quotient_mild hq hQ hne hu hv hs x]
  apply add_le_of_nonpos_right
  unfold heatDuhamel
  refine setIntegral_nonpos measurableSet_Ioo fun r hr => ?_
  rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
  refine integral_nonpos fun z => mul_nonpos_of_nonneg_of_nonpos (heatKernel_nonneg _ _) ?_
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (add_nonneg (hv.2.1 _ hr.1 _).1 (hu.2.1 _ hr.1 _).1)
      (by norm_num))) (ha r hr.1 z)

/-- Stability of the physical zero-start kernel for potentials with
a common integrable inverse-square-root bound. The proof uses
Gaussian domination for each insertion and the worker's factorial
bound to pass to the whole series. -/
theorem pointMassHeatSeries_zero_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → ℝ × ℝ → ℝ} {A₀ : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hAm : ∀ᶠ i in l, Measurable (A i))
    (hAb : ∀ᶠ i in l, ∀ r > 0, ∀ z, |A i (r,z)| ≤ B / Real.sqrt r)
    (hlim : ∀ r > 0, ∀ z, Tendsto (fun i => A i (r,z)) l (𝓝 (A₀ (r,z))))
    {s : ℝ} (hs : 0 < s) (y x : ℝ) :
    Tendsto (fun i => pointMassHeatSeries (A i) 0 y s x) l
      (𝓝 (pointMassHeatSeries A₀ 0 y s x)) := by
  have hterm (n : ℕ) : ∀ r > 0, ∀ z,
      Tendsto (fun i => pointMassHeatTerm (A i) 0 y n r z) l
        (𝓝 (pointMassHeatTerm A₀ 0 y n r z)) := by
    induction n with
    | zero =>
      intro r hr z
      exact tendsto_const_nhds
    | succ n ih =>
      intro r hr z
      let b := B * ((2 * B * Real.sqrt r)^n / (n ! : ℝ))
      let G := fun i (p : ℝ × ℝ) => A i p * pointMassHeatTerm (A i) 0 y n p.1 p.2
      let G₀ := fun p : ℝ × ℝ => A₀ p * pointMassHeatTerm A₀ 0 y n p.1 p.2
      let ν : Measure ℝ := volume.restrict (Ioo 0 r)
      have hg (i : ι) (hm : Measurable (A i))
          (hbi : ∀ a > 0, ∀ u, |A i (a,u)| ≤ B / Real.sqrt a)
          (a : ℝ) (ha : a ∈ Ioo 0 r) (u : ℝ) :
          |G i (a,u)| ≤ (b * (Real.sqrt a)⁻¹) * heatKernel (a-0) (u-y) := by
        have hn := abs_pointMassHeatTerm_zero_time_le hm hB hbi n ha.1 y u
        have hpow : (2 * B * Real.sqrt a)^n ≤ (2 * B * Real.sqrt r)^n :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha.2.le) (by positivity)) _
        have hh := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hpow (by positivity : 0 ≤ (n ! : ℝ))) (heatKernel_nonneg a (u-y))
        rw [abs_mul, sub_zero]
        exact (mul_le_mul (hbi a ha.1 u) (hn.trans hh) (abs_nonneg _)
          (div_nonneg hB (Real.sqrt_nonneg _))).trans_eq (by dsimp [b]; ring)
      have hi : ∀ᶠ i in l, Measurable (G i) :=
        hAm.mono fun i hm => hm.mul (pointMassHeatTerm_zero_measurable hm y n)
      have hbi := (integrableOn_invSqrt_pos hr.le).const_mul b
      change Tendsto (fun i => heatDuhamel (G i) 0 r z) l (𝓝 (heatDuhamel G₀ 0 r z))
      unfold heatDuhamel
      apply tendsto_integral_filter_of_dominated_convergence
        (fun a => (b * (Real.sqrt a)⁻¹) * heatKernel (r-0) (z-y))
      · exact hi.mono fun i hm => ((measurable_heatFlow_source_varying hm r).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · filter_upwards [hAm, hAb] with i hm hb
        have hsource := pointMassHeat_source_integrable (hm.mul (pointMassHeatTerm_zero_measurable hm y n))
          hbi (hg i hm hb) z
        exact (ae_restrict_mem measurableSet_Ioo).mono fun a ha => by
          rw [Real.norm_eq_abs]
          exact hsource.2.2 a ha
      · exact hbi.mul_const _
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 r) measurableSet_Ioo] with a ha
        simp only [heatFlow, if_pos (sub_pos.mpr ha.2)]
        let W := fun u => (b * (Real.sqrt a)⁻¹) *
          (heatKernel (r-a) (z-u) * heatKernel a (u-y))
        apply tendsto_integral_filter_of_dominated_convergence W
        · exact hi.mono fun i hm =>
            (((continuous_heatKernel (sub_pos.mpr ha.2)).measurable.comp
              (measurable_const.sub measurable_id)).mul
              (hm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        · filter_upwards [hAm, hAb] with i hm hb
          exact ae_of_all _ fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
            exact (mul_le_mul_of_nonneg_left ((hg i hm hb a ha u).trans_eq (by rw [sub_zero]))
              (heatKernel_nonneg _ _)).trans_eq (by dsimp [W]; ring)
        · exact (integrable_heatKernel_mul_heatKernel (sub_pos.mpr ha.2) ha.1 z y).const_mul _
        · exact ae_of_all _ fun u => ((hlim a ha.1 u).mul (ih a ha.1 u)).const_mul _
  exact tendsto_tsum_of_dominated_convergence
    ((Real.summable_pow_div_factorial (2*B*Real.sqrt s)).mul_right (heatKernel s (x-y)))
    (fun n => hterm n s hs x) (by
      filter_upwards [hAm, hAb] with i hm hb
      intro n
      simpa only [Real.norm_eq_abs] using abs_pointMassHeatTerm_zero_time_le hm hB hb n hs y x)


/-- The actual finite single-atom absorption profile is differentiable
in strength in terminal (L^1). The interval of admissible strengths
also gives the right derivative at strength zero. -/
theorem pointSource_hasDerivWithinAt_strength {q s y : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    {U : ℝ → ℝ × ℝ → ℝ} (hU : ∀ Q ≥ 0, IsPointSourceLimit Q y (U Q))
    {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hP : ∀ Q ≥ 0, ((P Q : ℝ → ℝ) =ᵐ[volume] fun x => U Q (s,x))) :
    ∃ M : ℝ →₁[(volume : Measure ℝ)] ℝ, HasDerivWithinAt P M (Ici 0) q ∧
      ((M : ℝ → ℝ) =ᵐ[volume] fun x => finitePointSourceKilledHeatKernel (U q) 0 s y x) := by
  let l : Filter ℝ := 𝓝[Ici 0 \ {q}] q
  let B := (q+1) * (Real.sqrt (2 * Real.pi))⁻¹
  let A := fun Q p => -((U Q p + U q p) / 2)
  let D := fun Q r x => pointMassHeatSeries (A Q) 0 y r x
  let K := fun x => finitePointSourceKilledHeatKernel (U q) 0 s y x
  let J := Real.exp (2 * B * Real.sqrt s)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hl : ∀ᶠ Q in l, 0 ≤ Q ∧ Q ≠ q ∧ Q ≤ q+1 := by
    have had : ∀ᶠ Q in l, Q ∈ Ici (0 : ℝ) \ {q} := self_mem_nhdsWithin
    have hnear : ∀ᶠ Q in l, Q < q+1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith : q < q+1)
    exact (had.and hnear).mono fun _ ⟨h₁,h₂⟩ => ⟨h₁.1, h₁.2, h₂.le⟩
  have hm (Q : ℝ) (hQ : 0 ≤ Q) : Measurable (A Q) :=
    (((hU Q hQ).1.add (hU q hq).1).div_const 2).neg
  have hb (Q : ℝ) (hQ : 0 ≤ Q) (hsmall : Q ≤ q+1) :
      ∀ r > 0, ∀ x, |A Q (r,x)| ≤ B / Real.sqrt r := by
    intro r hr x
    have hh (R : ℝ) (hR : 0 ≤ R) (hRs : R ≤ q+1) : |U R (r,x)| ≤ B / Real.sqrt r :=
      (point_profile_heat_bounds (hU R hR) hR hr x).2.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRs (by positivity)) (Real.sqrt_nonneg _))
    dsimp [A]
    rw [abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (hh Q hQ hsmall) (hh q hq (by linarith)))) (by norm_num)).trans_eq (by ring)
  have hbase : A q = -(U q) := by
    ext p
    dsimp [A]
    ring
  have hD (Q : ℝ) (hQ : 0 ≤ Q) (hsmall : Q ≤ q+1) {r : ℝ} (hr : 0 < r) (x : ℝ) :
      |D Q r x| ≤ Real.exp (2 * B * Real.sqrt r) * heatKernel r (x-y) :=
    pointMassHeatSeries_zero_abs_le (hm Q hQ) hB (hb Q hQ hsmall) hr y x
  have hgap {r : ℝ} (hr : 0 < r) (x : ℝ) :
      Tendsto (fun Q => U Q (r,x)) l (𝓝 (U q (r,x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun Q => |Q-q| * (Real.exp (2 * B * Real.sqrt r) * heatKernel r (x-y)))
        l (𝓝 0) := by
      have hc : Continuous (fun Q => |Q-q| * (Real.exp (2 * B * Real.sqrt r) * heatKernel r (x-y))) := by
        fun_prop
      have ht : Tendsto _ l (𝓝 (|q-q| * (Real.exp (2 * B * Real.sqrt r) * heatKernel r (x-y)))) :=
        hc.continuousWithinAt
      simpa only [sub_self, abs_zero, zero_mul] using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hl] with Q ⟨hQ,hne,hsmall⟩
    have he := pointSource_strength_quotient hq hQ hne (hU q hq) (hU Q hQ) hr x
    change (U Q (r,x) - U q (r,x)) / (Q-q) = D Q r x at he
    have he' := (div_eq_iff (sub_ne_zero.mpr hne)).1 he
    rw [Real.norm_eq_abs, he', abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hD Q hQ hsmall hr x) (abs_nonneg _)
  have hlim (x : ℝ) : Tendsto (fun Q => D Q s x) l (𝓝 (K x)) := by
    have hpot (r : ℝ) (hr : 0 < r) (z : ℝ) :
        Tendsto (fun Q => A Q (r,z)) l (𝓝 (A q (r,z))) := by
      exact (((hgap hr z).add tendsto_const_nhds).div_const 2).neg
    change Tendsto (fun Q => pointMassHeatSeries (A Q) 0 y s x) l
      (𝓝 (pointMassHeatSeries (-(U q)) 0 y s x))
    rw [← hbase]
    exact pointMassHeatSeries_zero_tendsto hB (hl.mono fun Q h => hm Q h.1)
      (hl.mono fun Q h => hb Q h.1 h.2.2) hpot hs y x
  have hK (x : ℝ) : |K x| ≤ J * heatKernel s (x-y) := by
    change |pointMassHeatSeries (-(U q)) 0 y s x| ≤ _
    rw [← hbase]
    exact hD q hq (by linarith) hs x
  have hkm (Q : ℝ) (hQ : 0 ≤ Q) (hsmall : Q ≤ q+1) : Measurable (D Q s) :=
    (pointMassHeatSeries_zero_measurable (hm Q hQ) hB (hb Q hQ hsmall) y).comp
      (measurable_const.prodMk measurable_id)
  have hKm : Measurable K := by
    change Measurable (pointMassHeatSeries (-(U q)) 0 y s)
    rw [← hbase]
    exact hkm q hq (by linarith)
  have hGauss : Integrable (fun x => heatKernel s (x-y)) := by
    have hm' (x : ℝ) : heatKernel s (x-y) = heatKernel s (y-x) := by
      rw [show x-y = -(y-x) by ring, heatKernel_neg]
    simpa only [hm'] using integrable_heatKernel_sub hs y
  have hiK : Integrable K :=
    (hGauss.const_mul J).mono' hKm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hK x)
  let M := hiK.toL1 K
  have hM : (M : ℝ → ℝ) =ᵐ[volume] K := Integrable.coeFn_toL1 _
  have hSlope : ∀ᶠ Q in l, ((slope P q Q : ℝ →₁[(volume : Measure ℝ)] ℝ) : ℝ → ℝ) =ᵐ[volume] D Q s := by
    filter_upwards [hl] with Q ⟨hQ,hne,_⟩
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (Q-q)⁻¹ (P Q - P q), Lp.coeFn_sub (P Q) (P q), hP Q hQ, hP q hq]
      with x hx₁ hx₂ hx₃ hx₄
    rw [hx₁, Pi.smul_apply, hx₂, Pi.sub_apply, hx₃, hx₄, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    exact pointSource_strength_quotient hq hQ hne (hU q hq) (hU Q hQ) hs x
  refine ⟨M, ?_, hM⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun Q => ‖slope P q Q - M‖) l (𝓝 0)
  have hInt : Tendsto (fun Q => ∫ x, |D Q s x - K x|) l (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (l := l) (μ := (volume : Measure ℝ)) (f := fun _ => (0 : ℝ))
      (fun x => (2 * J) * heatKernel s (x-y))
      (F := fun Q x => |D Q s x - K x|)
      (hl.mono fun Q h => ((hkm Q h.1 h.2.2).sub hKm).abs.aestronglyMeasurable)
      (hl.mono fun Q h => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans ((add_le_add (hD Q h.1 h.2.2 hs x) (hK x)).trans_eq (by ring)))
      (hGauss.const_mul (2 * J))
      (ae_of_all _ fun x => by simpa only [sub_self, abs_zero] using ((hlim x).sub (tendsto_const_nhds (x := K x))).abs)
    simpa only [integral_zero] using ht
  refine hInt.congr' ?_
  filter_upwards [hSlope] with Q hQ
  let f := slope P q Q - M
  have hi := L1.integrable_coeFn f
  have hf : ‖f‖ = ∫ x, ‖f x‖ := by
    have hn := Integrable.norm_toL1 (f : ℝ → ℝ) hi
    rw [Integrable.toL1_coeFn] at hn
    exact hn.trans (by simpa only [edist_zero_right] using
      (integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable).symm)
  change _ = ‖f‖
  rw [hf]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (slope P q Q) M, hQ, hM] with x hx hqx hmx
  rw [show f x = _ from hx, Pi.sub_apply, hqx, hmx, Real.norm_eq_abs]

end SBM.SelectionPointStrength
