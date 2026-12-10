import SBM.SelectionSignedScreenKernelRestart

open MeasureTheory Set

namespace SBM.SelectionSignedScreenSpatial

open SBM SBM.SelectionFiniteKernelComparison SBM.SelectionSignedScreenKernelRestart

/-- The first spatial derivative on a positive closed interior slab.
The measurability of the source is sufficient at the earlier slice. -/
theorem bounded_restarted_heat_first_spatial
    {a b T F N : ℝ} (hab : a < b) (hbT : b ≤ T)
    {w g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hf : Measurable (fun x => w (a,x))) (hF : ∀ y, |w (a,y)| ≤ F)
    (hN : ∀ r ∈ Icc a T, ∀ y, |g (r,y)| ≤ N)
    (hMild : ∀ r ∈ Icc b T, ∀ y,
      w (r,y) = heatFlow (fun z => w (a,z)) (r-a) y + heatDuhamel g a r y) :
    ContinuousOn w (Icc b T ×ˢ (univ : Set ℝ)) ∧
    ContinuousOn (fun p => deriv (fun y => w (p.1,y)) p.2) (Icc b T ×ˢ (univ : Set ℝ)) ∧
    ∃ M ≥ 0, ∀ r ∈ Icc b T, ∀ x,
      HasDerivAt (fun y => w (r,y)) (deriv (fun y => w (r,y)) x) x ∧
      |deriv (fun y => w (r,y)) x| ≤ M := by
  let S := Icc a T ×ˢ (univ : Set ℝ)
  let g' : S → ℝ := fun p => g p.1
  have hg' : Measurable g' := hg.comp measurable_subtype_coe
  obtain ⟨hc,hc',h⟩ := firstHeatDerivative hab hbT hf hF hg' (fun p => hN _ p.2.1 _)
  let v (p : ℝ × ℝ) := heatFlow (fun z => w (a,z)) (p.1-a) p.2 +
    heatDuhamel (extendSlabSource g') a p.1 p.2
  have hv (r : ℝ) (hr : r ∈ Icc b T) (x : ℝ) : v (r,x) = w (r,x) := by
    rw [hMild r hr x]
    dsimp only [v]
    congr 1
    unfold heatDuhamel
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      congr 1
      funext z
      let p : S := ⟨(t,z), ⟨ht.1.le,ht.2.le.trans hr.2⟩, mem_univ _⟩
      exact extendSlabSource_apply g' p
  have hslice (r : ℝ) (hr : r ∈ Icc b T) :
      (fun x => v (r,x)) = fun x => w (r,x) := funext (hv r hr)
  refine ⟨hc.congr (fun p hp => (hv p.1 hp.1 p.2).symm),
    hc'.congr (fun p hp => by rw [hslice p.1 hp.1]), ?_⟩
  let M := (F * Real.sqrt 2) * (Real.sqrt (b-a))⁻¹ +
    2*N*Real.sqrt 2*Real.sqrt (T-a)
  have hF₀ : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN a ⟨le_rfl,hab.le.trans hbT⟩ 0)
  refine ⟨M,by dsimp [M]; positivity, ?_⟩
  intro r hr x
  have hh := h (r,x) ⟨hr,mem_univ _⟩
  have hd := hh.1
  have hd' := hd.deriv
  change deriv (fun y => v (r,y)) x = _ at hd'
  rw [hslice r hr] at hd hd'
  exact ⟨hd'.symm ▸ hd, hd'.symm ▸ hh.2.2⟩

/-- The signed kernel is continuously spatially differentiable on
every positive slab, with a joint continuous bounded derivative. -/
theorem signed_kernel_first_spatial {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    {U : ℝ × ℝ → ℝ} (hU : Measurable U) {B b T : ℝ} (hB : 0 ≤ B)
    (hb : 0 < b) (hbT : b ≤ T)
    (hcap : ∀ r > 0, ∀ z, |U (r,z)| ≤ B*(Real.sqrt r)⁻¹) (y : ℝ) :
    let w (p : ℝ × ℝ) := kernelOn U 0 p.1 y p.2
    ContinuousOn w (Icc b T ×ˢ (univ : Set ℝ)) ∧
    ContinuousOn (fun p => deriv (fun z => w (p.1,z)) p.2) (Icc b T ×ˢ (univ : Set ℝ)) ∧
    ∃ M ≥ 0, ∀ r ∈ Icc b T, ∀ x,
      HasDerivAt (fun z => w (r,z)) (deriv (fun z => w (r,z)) x) x ∧
      |deriv (fun z => w (r,z)) x| ≤ M := by
  let a := b/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  let w (p : ℝ × ℝ) := kernelOn U 0 p.1 y p.2
  let g (p : ℝ × ℝ) := -(U p*w p)
  let E := Real.exp (2*B*Real.sqrt T)
  let F := E*heatKernel a 0
  have hw : Measurable w := measurable_kernelOn W hU hcap
    measurable_const measurable_fst measurable_const measurable_snd
  have hF (r : ℝ) (hr : r ∈ Icc a T) (z : ℝ) : |w (r,z)| ≤ F := by
    have hr₀ := ha.trans_le hr.1
    have hh := signed_zero_kernel_heat_comparison W hU hr₀ hcap y z
    have hp : 0 ≤ finitePointSourceKilledHeatKernel U 0 r y z :=
      (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le).trans hh.1
    dsimp [w,F]
    rw [kernelOn_eq le_rfl hr₀,abs_of_nonneg hp,mul_comm E]
    refine hh.2.trans (mul_le_mul ((heatKernel_le_at_zero hr₀ _).trans
        (heatKernel_zero_antitone ha hr.1)) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (heatKernel_nonneg _ _))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2) (by positivity)
  apply bounded_restarted_heat_first_spatial hab hbT ((hU.mul hw).neg)
    (hw.comp (measurable_const.prodMk measurable_id)) (hF a ⟨le_rfl,hab.le.trans hbT⟩)
    (N := (B*(Real.sqrt a)⁻¹)*F)
  · intro r hr z
    rw [abs_neg,abs_mul]
    have hA := (hcap r (ha.trans_le hr.1) z).trans
      (mul_le_mul_of_nonneg_left (inv_le_inv₀ (Real.sqrt_pos.mpr (ha.trans_le hr.1))
        (Real.sqrt_pos.mpr ha) |>.mpr (Real.sqrt_le_sqrt hr.1)) hB)
    exact mul_le_mul hA (hF r hr z) (abs_nonneg _) (by positivity)
  · exact fun r hr z => signed_zero_kernel_restart W hU hB ha (hab.trans_le hr.1) hcap y z

end SBM.SelectionSignedScreenSpatial
