import SBM.SelectionFinitePointMild
import SBM.SelectionPointStrength

open MeasureTheory Set Filter
open scoped BigOperators Topology Nat

namespace SBM.SelectionFinitePointStrength

open SBM SBM.SelectionFinitePointMild SBM.SelectionPointStrength

variable {ι : Type*} [Fintype ι]

theorem finiteHeat_sub_single {m n z : ι → ℝ} {j : ι}
    (h : ∀ i, i ≠ j → n i = m i) (t x : ℝ) :
    finiteHeat n z t x - finiteHeat m z t x = (n j - m j) * heatKernel t (x-z j) := by
  classical
  unfold finiteHeat
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · ring
  · exact fun i _ hi => by rw [h i hi, sub_self]
  · simp

private theorem regularized_zero {m z : ι → ℝ} {ε : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedFinitePoints m z ε u) (x : ℝ) :
    u (0,x) = finiteHeat m z ε x := by
  rw [(hu.2 0 le_rfl x).2.2, quadraticAbsorptionMap]
  simp [heatFlow, heatDuhamel]

/-- Synchronously regularizing both initial measures gives the exact
free Gaussian bound for the finite difference at the changed atom. -/
theorem finitePointLimit_oneAtom_abs_difference {m n z : ι → ℝ} {j : ι}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hj : ∀ i, i ≠ j → n i = m i)
    {u v : ℝ × ℝ → ℝ} (hu : IsFinitePointLimit m z u) (hv : IsFinitePointLimit n z v)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |v (s,x)-u (s,x)| ≤ |n j-m j| * heatKernel s (x-z j) := by
  let ε (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU using fun k => exists_isRegularizedFinitePoints (m := m) (z := z) hm (hε k)
  choose V hV using fun k => exists_isRegularizedFinitePoints (m := n) (z := z) hn (hε k)
  have hlim := ((hv.tendsto_of_sequence hε hε₀ hV hs x).sub
    (hu.tendsto_of_sequence hε hε₀ hU hs x)).abs
  have harg : Tendsto (fun k => s + ε k) atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add hε₀ (a := s)
  have hG := ((continuousAt_heatKernel_variance hs (x-z j)).tendsto.comp harg).const_mul |n j-m j|
  refine le_of_tendsto_of_tendsto' hlim hG (fun k => ?_)
  have h := ((hV k).compare_after hn hm (hε k) (hε k) (hU k) (a := 0)
    (s := s) le_rfl hs.le).1 x
  simp_rw [regularized_zero (hV k), regularized_zero (hU k), finiteHeat_sub_single hj,
    abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), sub_zero, heatFlow_const_mul,
    heatFlow_heatKernel_translate (hε k) hs.le] at h
  simpa only [add_comm (ε k) s] using h

private theorem heatDuhamel_linear {f g : ℝ × ℝ → ℝ} {s x c d : ℝ}
    (hf₁ : ∀ r ∈ Ioo 0 s, Integrable (fun y => heatKernel (s-r) (x-y) * f (r,y)))
    (hg₁ : ∀ r ∈ Ioo 0 s, Integrable (fun y => heatKernel (s-r) (x-y) * g (r,y)))
    (hf₂ : IntegrableOn (fun r => heatFlow (fun y => f (r,y)) (s-r) x) (Ioo 0 s))
    (hg₂ : IntegrableOn (fun r => heatFlow (fun y => g (r,y)) (s-r) x) (Ioo 0 s)) :
    heatDuhamel (fun p => c * f p + d * g p) 0 s x =
      c * heatDuhamel f 0 s x + d * heatDuhamel g 0 s x := by
  unfold heatDuhamel
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf₂.const_mul c) (hg₂.const_mul d)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [heatFlow, if_pos (sub_pos.mpr hr.2)]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hf₁ r hr).const_mul c) ((hg₁ r hr).const_mul d)]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

private theorem heatKernel_zero_invSqrt {r : ℝ} (hr : 0 < r) :
    heatKernel r 0 = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹ := by
  simp only [heatKernel, if_pos hr, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [Real.sqrt_mul (by positivity), mul_inv_rev, mul_comm]

private theorem profile_square_source {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {u : ℝ × ℝ → ℝ} (hu : IsFinitePointLimit m z u) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∀ r ∈ Ioo 0 s, Integrable (fun y => heatKernel (s-r) (x-y) * u (r,y)^2)) ∧
      IntegrableOn (fun r => heatFlow (fun y => u (r,y)^2) (s-r) x) (Ioo 0 s) := by
  let C := (∑ i, m i) * (Real.sqrt (2 * Real.pi))⁻¹
  have hC : 0 ≤ C := mul_nonneg (Finset.sum_nonneg fun i _ => hm i) (by positivity)
  have h := finiteHeat_source_integrable (m := m) (z := z) (show (0 : ℝ) ≤ 0 from le_rfl) (hu.1.pow_const 2)
    ((integrableOn_invSqrt_pos hs.le).const_mul C)
    (fun r hr y => by
      have hU := hu.2.1 r hr.1 y
      have hcap := hU.2.1.trans (finiteHeat_le_zero hm hr.1 y)
      rw [finiteHeat_kernel_zero_invSqrt hr.1, ← mul_assoc] at hcap
      rw [abs_of_nonneg (sq_nonneg _), pow_two, add_zero]
      exact mul_le_mul hcap hU.2.1 hU.1 (mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _)))) x
  exact ⟨h.1,h.2.1⟩

/-- Changing a single atom in the constructed finite-measure solution
gives the midpoint-killed linear point-mass equation with that
atom as its initial datum. -/
theorem finitePointLimit_strength_quotient_mild {m n z : ι → ℝ} {j : ι}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hj : ∀ i, i ≠ j → n i = m i)
    (hne : n j ≠ m j) {u v : ℝ × ℝ → ℝ}
    (hu : IsFinitePointLimit m z u) (hv : IsFinitePointLimit n z v)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (v (s,x)-u (s,x))/(n j-m j) = heatKernel s (x-z j) +
      heatDuhamel (fun p => -((v p+u p)/2) * ((v p-u p)/(n j-m j))) 0 s x := by
  let h := n j-m j
  let A := fun p => -((v p+u p)/2)
  let a := fun p => (v p-u p)/h
  have hh : h ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨hV₁,hV₂⟩ := profile_square_source hn hv hs x
  obtain ⟨hU₁,hU₂⟩ := profile_square_source hm hu hs x
  have hlin := heatDuhamel_linear (f := fun p => v p^2) (g := fun p => u p^2)
    (s := s) (x := x) (c := -1/(2*h)) (d := 1/(2*h)) hV₁ hU₁ hV₂ hU₂
  have he : (fun p => A p * a p) = fun p => (-1/(2*h)) * v p^2 + (1/(2*h)) * u p^2 := by
    ext p
    dsimp [A, a]
    field_simp
    ring
  change a (s,x) = _ + heatDuhamel (fun p => A p * a p) 0 s x
  rw [he, hlin]
  dsimp only [a]
  rw [(hv.2.1 s hs x).2.2, (hu.2.1 s hs x).2.2]
  have hfree := finiteHeat_sub_single (z := z) hj s x
  change finiteHeat n z s x - finiteHeat m z s x = h * heatKernel s (x-z j) at hfree
  rw [show finiteHeat n z s x - 1/2 * heatDuhamel (fun p => v p^2) 0 s x -
    (finiteHeat m z s x - 1/2 * heatDuhamel (fun p => u p^2) 0 s x) =
    (finiteHeat n z s x - finiteHeat m z s x) -
      1/2 * (heatDuhamel (fun p => v p^2) 0 s x - heatDuhamel (fun p => u p^2) 0 s x) by ring,
    hfree]
  field_simp
  ring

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



private theorem midpoint_cap {m n z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    {u v : ℝ × ℝ → ℝ} (hu : IsFinitePointLimit m z u) (hv : IsFinitePointLimit n z v)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |-((v (r,x)+u (r,x))/2)| ≤
      (((∑ i, m i)+(∑ i, n i)) * (Real.sqrt (2*Real.pi))⁻¹ / 2) / Real.sqrt r := by
  have hU := hu.2.1 r hr x
  have hV := hv.2.1 r hr x
  have h₁ := hU.2.1.trans (finiteHeat_le_zero hm hr x)
  have h₂ := hV.2.1.trans (finiteHeat_le_zero hn hr x)
  rw [abs_neg, abs_of_nonneg (div_nonneg (add_nonneg hV.1 hU.1) (by norm_num))]
  exact (div_le_div_of_nonneg_right (add_le_add h₂ h₁) (by norm_num)).trans_eq (by
    rw [finiteHeat_kernel_zero_invSqrt hr]
    ring)

/-- The finite quotient at any atom, including an atom distinct from
all the others, is the physical zero-start midpoint kernel. The
synchronized regularization bound supplies precisely the single
Gaussian envelope required by zero-start mild uniqueness. -/
theorem finitePointLimit_strength_quotient {m n z : ι → ℝ} {j : ι}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hj : ∀ i, i ≠ j → n i = m i)
    (hne : n j ≠ m j) {u v : ℝ × ℝ → ℝ}
    (hu : IsFinitePointLimit m z u) (hv : IsFinitePointLimit n z v)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (v (s,x)-u (s,x))/(n j-m j) =
      finitePointSourceKilledHeatKernel (fun p => (v p+u p)/2) 0 s (z j) x := by
  let A := fun p => -((v p+u p)/2)
  let a := fun p => (v p-u p)/(n j-m j)
  let B := ((∑ i, m i)+(∑ i, n i)) * (Real.sqrt (2*Real.pi))⁻¹ / 2
  let L := Real.exp (2*B*Real.sqrt s)
  let H := fun p : ℝ × ℝ => pointMassHeatSeries A 0 (z j) p.1 p.2
  let w := fun p => a p - H p
  have hB : 0 ≤ B := by
    have h₁ : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hm i
    have h₂ : 0 ≤ ∑ i, n i := Finset.sum_nonneg fun i _ => hn i
    unfold B
    positivity
  have hA : Measurable A := ((hv.1.add hu.1).div_const 2).neg
  have ha : Measurable a := (hv.1.sub hu.1).div_const _
  have hAb : ∀ r > 0, ∀ y, |A (r,y)| ≤ B / Real.sqrt r := fun _ hr y => midpoint_cap hm hn hu hv hr y
  have hab (r : ℝ) (hr : 0 < r) (y : ℝ) : |a (r,y)| ≤ heatKernel r (y-z j) := by
    dsimp only [a]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne)), mul_comm]
    exact finitePointLimit_oneAtom_abs_difference hm hn hj hu hv hr y
  have hH : Measurable H := pointMassHeatSeries_zero_measurable hA hB hAb (z j)
  have hHb (r : ℝ) (hr : r ∈ Ioc 0 s) (y : ℝ) : |H (r,y)| ≤ L * heatKernel r (y-z j) :=
    (pointMassHeatSeries_zero_abs_le hA hB hAb hr.1 (z j) y).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2)
        (mul_nonneg zero_le_two hB))) (heatKernel_nonneg _ _))
  have hwB (r : ℝ) (hr : r ∈ Ioc 0 s) (y : ℝ) : |w (r,y)| ≤ (1+L) * heatKernel r (y-z j) := by
    exact (abs_sub _ _).trans (by rw [add_mul, one_mul]; exact add_le_add (hab r hr.1 y) (hHb r hr y))
  have hwEq (r : ℝ) (hr : r ∈ Ioc 0 s) (y : ℝ) :
      w (r,y) = heatDuhamel (fun p => A p * w p) 0 r y := by
    obtain ⟨ha₁, ha₂, _⟩ := pointMassHeat_source_integrable (hA.mul ha) (y := z j)
      ((integrableOn_invSqrt_pos hr.1.le).const_mul B)
      (fun l hl z' => by
        rw [abs_mul, sub_zero]
        exact (mul_le_mul (hAb l hl.1 z') (hab l hl.1 z') (abs_nonneg _)
          (div_nonneg hB (Real.sqrt_nonneg _))).trans_eq (by ring)) y
    obtain ⟨hH₁, hH₂, _⟩ := pointMassHeat_source_integrable (hA.mul hH) (y := z j)
      ((integrableOn_invSqrt_pos hr.1.le).const_mul (B*L))
      (fun l hl z' => by
        rw [abs_mul, sub_zero]
        exact (mul_le_mul (hAb l hl.1 z') (hHb l ⟨hl.1, hl.2.le.trans hr.2⟩ z')
          (abs_nonneg _) (div_nonneg hB (Real.sqrt_nonneg _))).trans_eq (by ring)) y
    have he : (fun p => A p * w p) = fun p => 1 * (A p * a p) + (-1) * (A p * H p) := by
      ext p
      dsimp only [w]
      ring
    have hEqA : a (r,y) = heatKernel r (y-z j) + heatDuhamel (fun p => A p * a p) 0 r y :=
      finitePointLimit_strength_quotient_mild hm hn hj hne hu hv hr.1 y
    have hEqH : H (r,y) = heatKernel r (y-z j) + heatDuhamel (fun p => A p * H p) 0 r y :=
      pointMassHeatSeries_zero_time_mild hA hB hAb hr.1 (z j) y
    rw [he, heatDuhamel_linear (f := fun p => A p * a p) (g := fun p => A p * H p)
      (s := r) (x := y) (c := 1) (d := -1) (fun l hl => (ha₁ l hl).1)
      (fun l hl => (hH₁ l hl).1) ha₂ hH₂]
    change a (r,y) - H (r,y) = _
    rw [hEqA, hEqH]
    ring
  exact sub_eq_zero.mp (pointMassHeat_zero_time_zero_of_homogeneous_mild hA (ha.sub hH)
    hB hAb hwB hwEq s ⟨hs, le_rfl⟩ x)


/-- The first finite quotient used as the mixed perturbation source
is nonnegative and dominated by the free Gaussian at the varied atom. -/
theorem finitePointLimit_strength_quotient_mem_Icc {m n z : ι → ℝ} {j : ι}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i) (hj : ∀ i, i ≠ j → n i = m i)
    (hne : n j ≠ m j) {u v : ℝ × ℝ → ℝ}
    (hu : IsFinitePointLimit m z u) (hv : IsFinitePointLimit n z v)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (v (s,x)-u (s,x))/(n j-m j) ∈ Icc 0 (heatKernel s (x-z j)) := by
  classical
  have hnonneg : 0 ≤ (v (s,x)-u (s,x))/(n j-m j) := by
    rcases le_total (m j) (n j) with hj' | hj'
    · have hle (i : ι) : m i ≤ n i := by
        by_cases hi : i = j
        · simpa [hi] using hj'
        · exact (hj i hi).ge
      exact div_nonneg (sub_nonneg.mpr (hu.mono_mass hm hle hv hs x)) (sub_nonneg.mpr hj')
    · have hle (i : ι) : n i ≤ m i := by
        by_cases hi : i = j
        · simpa [hi] using hj'
        · exact (hj i hi).le
      rw [div_eq_mul_inv]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hv.mono_mass hn hle hu hs x))
        (inv_nonpos.mpr (sub_nonpos.mpr hj'))
  refine ⟨hnonneg, ?_⟩
  rw [← abs_of_nonneg hnonneg, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne)), mul_comm]
  exact finitePointLimit_oneAtom_abs_difference hm hn hj hu hv hs x

/-- Differentiate the strength of a chosen atom in the actual finite
family of nonlinear mild solutions. This is an (L^1) derivative on
the admissible strengths, hence right-sided when the chosen mass is zero. -/
theorem finitePointLimit_hasDerivWithinAt_strength [DecidableEq ι]
    {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (j : ι) {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    {U : ℝ → ℝ × ℝ → ℝ} (hU : ∀ Q ≥ 0, IsFinitePointLimit (Function.update m j Q) z (U Q))
    {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hP : ∀ Q ≥ 0, ((P Q : ℝ → ℝ) =ᵐ[volume] fun x => U Q (s,x))) :
    ∃ M : ℝ →₁[(volume : Measure ℝ)] ℝ, HasDerivWithinAt P M (Ici 0) q ∧
      ((M : ℝ → ℝ) =ᵐ[volume] fun x => finitePointSourceKilledHeatKernel (U q) 0 s (z j) x) := by
  let l : Filter ℝ := 𝓝[Ici 0 \ {q}] q
  let mass : ℝ → ι → ℝ := fun Q => Function.update m j Q
  let B := (∑ i, mass (q+1) i) * (Real.sqrt (2 * Real.pi))⁻¹
  let A := fun Q p => -((U Q p + U q p) / 2)
  let D := fun Q r x => pointMassHeatSeries (A Q) 0 (z j) r x
  let K := fun x => finitePointSourceKilledHeatKernel (U q) 0 s (z j) x
  let G := fun x => heatKernel s (x-z j)
  let J := Real.exp (2 * B * Real.sqrt s)
  have hmass (Q : ℝ) (hQ : 0 ≤ Q) (i : ι) : 0 ≤ mass Q i := by
    by_cases hi : i = j
    · subst i; simpa [mass] using hQ
    · simpa [mass, Function.update_of_ne hi] using hm i
  have hmassle (Q : ℝ) (hQ : Q ≤ q+1) (i : ι) : mass Q i ≤ mass (q+1) i := by
    by_cases hi : i = j
    · subst i; simpa [mass] using hQ
    · simp [mass, Function.update_of_ne hi]
  have hBj : 0 ≤ ∑ i, mass (q+1) i := Finset.sum_nonneg fun i _ => hmass _ (by linarith) i
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsingle (Q : ℝ) : ∀ i, i ≠ j → mass Q i = mass q i := by
    intro i hi
    simp [mass, Function.update_of_ne hi]
  have hl : ∀ᶠ Q in l, 0 ≤ Q ∧ Q ≠ q ∧ Q ≤ q+1 := by
    have had : ∀ᶠ Q in l, Q ∈ Ici (0 : ℝ) \ {q} := self_mem_nhdsWithin
    have hnear : ∀ᶠ Q in l, Q < q+1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith : q < q+1)
    exact (had.and hnear).mono fun _ ⟨h₁,h₂⟩ => ⟨h₁.1, h₁.2, h₂.le⟩
  have hmA (Q : ℝ) (hQ : 0 ≤ Q) : Measurable (A Q) :=
    (((hU Q hQ).1.add (hU q hq).1).div_const 2).neg
  have hb (Q : ℝ) (hQ : 0 ≤ Q) (hsmall : Q ≤ q+1) :
      ∀ r > 0, ∀ x, |A Q (r,x)| ≤ B / Real.sqrt r := by
    intro r hr x
    have hcap (R : ℝ) (hR : 0 ≤ R) (hRs : R ≤ q+1) : |U R (r,x)| ≤ B / Real.sqrt r := by
      have hu := (hU R hR).2.1 r hr x
      rw [abs_of_nonneg hu.1]
      refine (hu.2.1.trans (finiteHeat_le_zero (hmass R hR) hr x)).trans ?_
      rw [finiteHeat_kernel_zero_invSqrt hr, ← mul_assoc, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun i _ => hmassle R hRs i) (by positivity)) (by positivity)
    dsimp [A]
    rw [abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (hcap Q hQ hsmall) (hcap q hq (by linarith)))) (by norm_num)).trans_eq (by ring)
  have hbase : A q = -(U q) := by ext p; dsimp [A]; ring
  have hgap {r : ℝ} (hr : 0 < r) (x : ℝ) : Tendsto (fun Q => U Q (r,x)) l (𝓝 (U q (r,x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hc : Continuous (fun Q => |Q-q| * heatKernel r (x-z j)) := by fun_prop
    have ht : Tendsto _ l (𝓝 (|q-q| * heatKernel r (x-z j))) := hc.continuousWithinAt
    have hz : Tendsto (fun Q => |Q-q| * heatKernel r (x-z j)) l (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hl] with Q ⟨hQ,_,_⟩
    simpa only [Real.norm_eq_abs, mass, Function.update_self] using
      (finitePointLimit_oneAtom_abs_difference (hmass q hq) (hmass Q hQ) (hsingle Q)
        (hU q hq) (hU Q hQ) hr x)
  have hlim (x : ℝ) : Tendsto (fun Q => D Q s x) l (𝓝 (K x)) := by
    have hpot (r : ℝ) (hr : 0 < r) (y : ℝ) :
        Tendsto (fun Q => A Q (r,y)) l (𝓝 (A q (r,y))) :=
      (((hgap hr y).add tendsto_const_nhds).div_const 2).neg
    change Tendsto (fun Q => pointMassHeatSeries (A Q) 0 (z j) s x) l
      (𝓝 (pointMassHeatSeries (-(U q)) 0 (z j) s x))
    rw [← hbase]
    exact pointMassHeatSeries_zero_tendsto hB (hl.mono fun Q h => hmA Q h.1)
      (hl.mono fun Q h => hb Q h.1 h.2.2) hpot hs (z j) x
  have hD (Q : ℝ) (hQ : 0 ≤ Q) (hsmall : Q ≤ q+1) (x : ℝ) : |D Q s x| ≤ J * G x :=
    pointMassHeatSeries_zero_abs_le (hmA Q hQ) hB (hb Q hQ hsmall) hs (z j) x
  have hDeq : D q s = K := by unfold D K finitePointSourceKilledHeatKernel; rw [hbase]
  have hK (x : ℝ) : |K x| ≤ J * G x := hDeq ▸ hD q hq (by linarith) x
  have hDm (Q : ℝ) (hQ : 0 ≤ Q) (hsmall : Q ≤ q+1) : Measurable (D Q s) :=
    (pointMassHeatSeries_zero_measurable (hmA Q hQ) hB (hb Q hQ hsmall) (z j)).comp
      (measurable_const.prodMk measurable_id)
  have hKm : Measurable K := hDeq ▸ hDm q hq (by linarith)
  have hGi : Integrable G := by
    have hh (x : ℝ) : G x = heatKernel s (z j-x) := by
      dsimp [G]
      rw [show x-z j = -(z j-x) by ring, heatKernel_neg]
    exact (integrable_heatKernel_sub hs (z j)).congr (ae_of_all _ fun x => (hh x).symm)
  have hiK : Integrable K := (hGi.const_mul J).mono' hKm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hK x))
  let M := hiK.toL1 K
  have hM : (M : ℝ → ℝ) =ᵐ[volume] K := Integrable.coeFn_toL1 _
  have hSlope : ∀ᶠ Q in l, ((slope P q Q : ℝ →₁[(volume : Measure ℝ)] ℝ) : ℝ → ℝ) =ᵐ[volume] D Q s := by
    filter_upwards [hl] with Q ⟨hQ,hne,_⟩
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (Q-q)⁻¹ (P Q - P q), Lp.coeFn_sub (P Q) (P q), hP Q hQ, hP q hq]
      with x hx₁ hx₂ hx₃ hx₄
    rw [hx₁, Pi.smul_apply, hx₂, Pi.sub_apply, hx₃, hx₄, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    have hd : mass Q j ≠ mass q j := by simpa only [mass, Function.update_self] using hne
    simpa only [mass, Function.update_self] using
      (finitePointLimit_strength_quotient (hmass q hq) (hmass Q hQ) (hsingle Q) hd (hU q hq) (hU Q hQ) hs x)
  refine ⟨M, ?_, hM⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun Q => ‖slope P q Q - M‖) l (𝓝 0)
  have hInt : Tendsto (fun Q => ∫ x, |D Q s x - K x|) l (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (l := l) (μ := (volume : Measure ℝ)) (f := fun _ => (0 : ℝ))
      (fun x => (2 * J) * G x)
      (F := fun Q x => |D Q s x - K x|)
      (hl.mono fun Q h => ((hDm Q h.1 h.2.2).sub hKm).abs.aestronglyMeasurable)
      (hl.mono fun Q h => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans ((add_le_add (hD Q h.1 h.2.2 x) (hK x)).trans_eq (by ring)))
      (hGi.const_mul (2 * J))
      (ae_of_all _ fun x => by simpa only [sub_self, abs_zero] using
        ((hlim x).sub (tendsto_const_nhds (x := K x))).abs)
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

end SBM.SelectionFinitePointStrength
