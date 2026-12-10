import SBM.SelectionFiniteKernelComparison
import SBM.PointMassHeatRestart

open MeasureTheory Set
open scoped BigOperators

namespace SBM.SelectionFiniteKernelRestart

open SBM SBM.SelectionFinitePointMild SBM.SelectionFiniteKernelComparison
open SBM.SelectionScreenedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

private theorem atomic_potential_cap {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k)
    {U : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    U (r,x) ∈ Icc 0 (((∑ k, m k)*kernelConstant) * (Real.sqrt r)⁻¹) := by
  refine ⟨(hU.2.1 r hr x).1, ((hU.2.1 r hr x).2.1.trans (finiteHeat_le_zero hm hr x)).trans_eq ?_⟩
  rw [finiteHeat_kernel_zero_invSqrt hr, mul_assoc]
  rfl

/-- Restart the zero-start physical kernel of the actual finite
atomic profile. The inverse-square-root coefficient bound holds in
the whole time range down to zero. -/
theorem finitePoint_zero_kernel_restart (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {U : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U)
    {a t : ℝ} (ha : 0 < a) (hat : a < t) (y x : ℝ) :
    kernelOn U 0 t y x =
      heatFlow (fun w => kernelOn U 0 a y w) (t-a) x +
        heatDuhamel (fun p => -(U p * kernelOn U 0 p.1 y p.2)) a t x := by
  let L := (∑ k, m k)*kernelConstant
  let w (p : ℝ × ℝ) := kernelOn U 0 p.1 y p.2
  let g (p : ℝ × ℝ) := -(U p * w p)
  have hL : 0 ≤ L := by
    dsimp [L,kernelConstant]
    exact mul_nonneg (Finset.sum_nonneg fun k _ => hm k) (by positivity)
  have hA (r : ℝ) (hr : 0 < r) (z' : ℝ) : |(-U) (r,z')| ≤ L / Real.sqrt r := by
    rw [Pi.neg_apply, abs_neg, abs_of_nonneg (atomic_potential_cap hm hU hr z').1, div_eq_mul_inv]
    exact (atomic_potential_cap hm hU hr z').2
  have hw : Measurable w :=
    measurable_kernelOn W hU.1
      (fun r hr z' => (abs_of_nonneg (atomic_potential_cap hm hU hr z').1).trans_le
        (atomic_potential_cap hm hU hr z').2)
      measurable_const measurable_fst measurable_const measurable_snd
  have hg : Measurable g := (hU.1.mul hw).neg
  have hbound (r : ℝ) (hr : r ∈ Ioo 0 t) (z' : ℝ) :
      |g (r,z')| ≤ (L * (Real.sqrt r)⁻¹) * heatKernel (r-0) (z'-y) := by
    have hU₀ := atomic_potential_cap hm hU hr.1 z'
    have hK := finitePoint_kernel_mem_Icc_free W hm hU le_rfl hr.1 y z'
    dsimp [g,w]
    rw [kernelOn_eq le_rfl hr.1, abs_neg, abs_mul, abs_of_nonneg hU₀.1, abs_of_nonneg hK.1]
    exact mul_le_mul hU₀.2 hK.2 hK.1 (mul_nonneg hL (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hEq (r : ℝ) (hr : 0 < r) (z' : ℝ) :
      w (r,z') = heatKernel (r-0) (z'-y) + heatDuhamel g 0 r z' := by
    have h := pointMassHeatSeries_zero_time_mild (A := -U) hU.1.neg hL hA hr y z'
    rw [show w (r,z') = pointMassHeatSeries (-U) 0 y r z' by
      simp only [w, kernelOn_eq le_rfl hr, finitePointSourceKilledHeatKernel]]
    rw [h, sub_zero]
    congr 1
    unfold heatDuhamel
    refine setIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
    refine congrArg (fun f : ℝ → ℝ => heatFlow f (r-b) z') ?_
    funext z''
    simp only [g,w, Pi.neg_apply, kernelOn_eq le_rfl hb.1, finitePointSourceKilledHeatKernel, neg_mul]
  exact pointMass_mild_restart hg ha hat ((integrableOn_invSqrt_pos (ha.trans hat).le).const_mul L)
    hbound (hEq a ha) (hEq t (ha.trans hat)) x

/-- The exact mixed difference on a positive slab solves the forced
linear mild equation with the perturbed killing. Its extra source is
the change in the potential times the unperturbed kernel. -/
theorem finitePoint_zero_kernel_sub_restart (W : PhysicalBridgeDrivingLaw μ)
    {m n z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) (hn : ∀ k, 0 ≤ n k)
    {U V : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U) (hV : IsFinitePointLimit n z V)
    {a t : ℝ} (ha : 0 < a) (hat : a < t) (y x : ℝ) :
    let D := fun p : ℝ × ℝ => kernelOn U 0 p.1 y p.2
    let w := fun p : ℝ × ℝ => kernelOn V 0 p.1 y p.2 - D p
    w (t,x) = heatFlow (fun z' => w (a,z')) (t-a) x +
      heatDuhamel (fun p => -(V p * w p) - (V p-U p) * D p) a t x := by
  let D (p : ℝ × ℝ) := kernelOn U 0 p.1 y p.2
  let E (p : ℝ × ℝ) := kernelOn V 0 p.1 y p.2
  let w (p : ℝ × ℝ) := E p - D p
  let G := fun p => -(V p * E p)
  let F := fun p => -(U p * D p)
  change E (t,x) - D (t,x) = _
  have hD : Measurable D :=
    measurable_kernelOn W hU.1
      (fun r hr z' => (abs_of_nonneg (atomic_potential_cap hm hU hr z').1).trans_le
        (atomic_potential_cap hm hU hr z').2)
      measurable_const measurable_fst measurable_const measurable_snd
  have hE : Measurable E :=
    measurable_kernelOn W hV.1
      (fun r hr z' => (abs_of_nonneg (atomic_potential_cap hn hV hr z').1).trans_le
        (atomic_potential_cap hn hV hr z').2)
      measurable_const measurable_fst measurable_const measurable_snd
  have hG : Measurable G := (hV.1.mul hE).neg
  have hF : Measurable F := (hU.1.mul hD).neg
  have hDb (z' : ℝ) : |D (a,z')| ≤ heatKernel a 0 := by
    have h := finitePoint_kernel_mem_Icc_free W hm hU le_rfl ha y z'
    dsimp only [D]
    rw [kernelOn_eq le_rfl ha, abs_of_nonneg h.1]
    simpa only [sub_zero] using h.2.trans (heatKernel_le_at_zero (sub_pos.mpr ha) _)
  have hEb (z' : ℝ) : |E (a,z')| ≤ heatKernel a 0 := by
    have h := finitePoint_kernel_mem_Icc_free W hn hV le_rfl ha y z'
    dsimp only [E]
    rw [kernelOn_eq le_rfl ha, abs_of_nonneg h.1]
    simpa only [sub_zero] using h.2.trans (heatKernel_le_at_zero (sub_pos.mpr ha) _)
  have hFb (r : ℝ) (hr : r ∈ Ioo a t) (z' : ℝ) :
      |F (r,z')| ≤ (∑ k, m k) * heatKernel a 0 ^ 2 := by
    have hr₀ := ha.trans hr.1
    have hU₀ := hU.2.1 r hr₀ z'
    have hK := finitePoint_kernel_mem_Icc_free W hm hU le_rfl hr₀ y z'
    have hk := (heatKernel_le_at_zero hr₀ (z'-y)).trans (heatKernel_zero_antitone ha hr.1.le)
    dsimp only [F,D]
    rw [kernelOn_eq le_rfl hr₀, abs_neg, abs_mul, abs_of_nonneg hU₀.1, abs_of_nonneg hK.1]
    have h₁ : U (r,z') ≤ (∑ k, m k) * heatKernel a 0 :=
      (hU₀.2.1.trans (finiteHeat_le_zero hm hr₀ z')).trans
        (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone ha hr.1.le)
          (Finset.sum_nonneg fun k _ => hm k))
    have h₂ : finitePointSourceKilledHeatKernel U 0 r y z' ≤ heatKernel a 0 :=
      (by simpa only [sub_zero] using hK.2 : _ ≤ heatKernel r (z'-y)).trans hk
    calc
      _ ≤ ((∑ k, m k) * heatKernel a 0) * heatKernel a 0 :=
        mul_le_mul h₁ h₂ hK.1 (mul_nonneg (Finset.sum_nonneg fun k _ => hm k) (heatKernel_nonneg _ _))
      _ = _ := by ring
  have hGb (r : ℝ) (hr : r ∈ Ioo a t) (z' : ℝ) :
      |G (r,z')| ≤ (∑ k, n k) * heatKernel a 0 ^ 2 := by
    have hr₀ := ha.trans hr.1
    have hV₀ := hV.2.1 r hr₀ z'
    have hK := finitePoint_kernel_mem_Icc_free W hn hV le_rfl hr₀ y z'
    have hk := (heatKernel_le_at_zero hr₀ (z'-y)).trans (heatKernel_zero_antitone ha hr.1.le)
    dsimp only [G,E]
    rw [kernelOn_eq le_rfl hr₀, abs_neg, abs_mul, abs_of_nonneg hV₀.1, abs_of_nonneg hK.1]
    have h₁ : V (r,z') ≤ (∑ k, n k) * heatKernel a 0 :=
      (hV₀.2.1.trans (finiteHeat_le_zero hn hr₀ z')).trans
        (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone ha hr.1.le)
          (Finset.sum_nonneg fun k _ => hn k))
    have h₂ : finitePointSourceKilledHeatKernel V 0 r y z' ≤ heatKernel a 0 :=
      (by simpa only [sub_zero] using hK.2 : _ ≤ heatKernel r (z'-y)).trans hk
    calc
      _ ≤ ((∑ k, n k) * heatKernel a 0) * heatKernel a 0 :=
        mul_le_mul h₁ h₂ hK.1 (mul_nonneg (Finset.sum_nonneg fun k _ => hn k) (heatKernel_nonneg _ _))
      _ = _ := by ring
  have hheat : heatFlow (fun z' => w (a,z')) (t-a) x =
      heatFlow (fun z' => E (a,z')) (t-a) x - heatFlow (fun z' => D (a,z')) (t-a) x := by
    have hDm : Measurable (fun z' => D (a,z')) := hD.comp (measurable_const.prodMk measurable_id)
    have hEm : Measurable (fun z' => E (a,z')) := hE.comp (measurable_const.prodMk measurable_id)
    have hn : heatFlow (fun z' => -D (a,z')) (t-a) x = -heatFlow (fun z' => D (a,z')) (t-a) x := by
      simpa only [neg_one_mul] using heatFlow_const_mul (fun z' => D (a,z')) (-1) (t-a) x
    have h := heatFlow_add_bounded hEm hDm.neg hEb
      (fun z' => by rw [abs_neg]; exact hDb z') (t-a) x
    rw [hn] at h
    simpa only [w, sub_eq_add_neg] using h
  have hsource : (fun p => -(V p * w p) - (V p-U p) * D p) = fun p => G p-F p := by
    funext p
    dsimp [G,F,w]
    ring
  have hEk : E (t,x) = heatFlow (fun z' => E (a,z')) (t-a) x + heatDuhamel G a t x :=
    finitePoint_zero_kernel_restart W hn hV ha hat y x
  have hDk : D (t,x) = heatFlow (fun z' => D (a,z')) (t-a) x + heatDuhamel F a t x :=
    finitePoint_zero_kernel_restart W hm hU ha hat y x
  rw [hheat, hsource, heatDuhamel_sub_bounded hG hF hGb hFb, hEk, hDk]
  ring

end SBM.SelectionFiniteKernelRestart
