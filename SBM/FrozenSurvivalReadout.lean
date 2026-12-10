import SBM.FrozenSelectedGrowthStop
import SBM.ContinuousMarginReadout

open Filter Set MeasureTheory

namespace SBM

/-- The survival gate can be read from countably many gap observations.
Using the affine grid makes the same formula measurable jointly in
the sample and observation time. -/
def frozenSurvivalReadout {Ω : Type} (mass : Ω → ℝ → ℝ) (a m c κ : ℝ) (ω : Ω) (t : ℝ) : Prop :=
  ∃ n : ℕ, ∀ i : ℕ, let r := a+(t-a)*(marginGrid i : ℝ)
    (1 : ℝ)/((n : ℝ)+1) ≤ mass ω r - c*(m+(r-a))^(1+κ)

theorem measurableSet_frozenSurvivalReadout {Ω : Type} [MeasurableSpace Ω] {mass : Ω → ℝ → ℝ}
    (hM : Measurable (fun z : Ω × ℝ => mass z.1 z.2)) (a m c κ : ℝ) :
    MeasurableSet {p : Ω × ℝ | frozenSurvivalReadout mass a m c κ p.1 p.2} := by
  let r (i : ℕ) (t : ℝ) := a+(t-a)*(marginGrid i : ℝ)
  have hr (i : ℕ) : Measurable (fun p : Ω × ℝ => r i p.2) :=
    ((measurable_snd.sub_const a).mul_const (marginGrid i : ℝ)).const_add a
  have he : {p : Ω × ℝ | frozenSurvivalReadout mass a m c κ p.1 p.2} =
      ⋃ n : ℕ, ⋂ i : ℕ, {p : Ω × ℝ | (1 : ℝ)/((n : ℝ)+1) ≤
        mass p.1 (r i p.2) - c*(m+(r i p.2-a))^(1+κ)} := by
    ext p
    simp only [frozenSurvivalReadout,mem_setOf_eq,mem_iUnion,mem_iInter,r]
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
  exact measurableSet_le measurable_const ((hM.comp (measurable_fst.prodMk (hr i))).sub
    (((hr i).sub_const a).const_add m |>.pow_const (1+κ) |>.const_mul c))

namespace FrozenSelectedGrowthStop

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {a T m κ c low high : ℝ} {j Z : Field Ω}

/-- Pointwise almost-sure versions of the frozen gap suffice to read
the growth stop. The countable readout can therefore use the raw
chronological prefix rather than the chosen continuous mass version. -/
theorem survival_ae_eq_readout (S : FrozenSelectedGrowthStop W a T m κ c low high j Z)
    (hm : 0 < m) {t : ℝ} (ht : t ∈ Ico a T) {mass : Ω → ℝ → ℝ}
    (hMass : ∀ r ∈ Icc a T, (fun ω => mass ω r) =ᵐ[P] S.M r) :
    ∀ᵐ ω ∂P, ω ∈ S.event → (t < S.τ ω ↔ frozenSurvivalReadout mass a m c κ ω t) := by
  let r (i : ℕ) := a+(t-a)*(marginGrid i : ℝ)
  have hr (i : ℕ) : r i ∈ Icc a T := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht.1) (marginGrid i).2.1),?_⟩
    dsimp [r]
    linarith [mul_le_mul_of_nonneg_left (marginGrid i).2.2 (sub_nonneg.mpr ht.1),ht.2.le]
  have hAll : ∀ᵐ ω ∂P, ∀ i, mass ω (r i) = S.M (r i) ω :=
    ae_all_iff.2 fun i => hMass (r i) (hr i)
  filter_upwards [hAll] with ω hω hE
  have hPow : ContinuousOn (fun x : ℝ => c*(m+(x-a))^(1+κ)) (Icc a t) := by
    intro x hx
    have hp : 0 < m+(x-a) := add_pos_of_pos_of_nonneg hm (sub_nonneg.mpr hx.1)
    have hInner : ContinuousAt (fun v : ℝ => m+(v-a)) x := by fun_prop
    have hOuter : ContinuousAt (fun v : ℝ => v^(1+κ)) (m+(x-a)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl hp.ne')
    have hComp : ContinuousAt ((fun v : ℝ => v^(1+κ)) ∘ (fun v : ℝ => m+(v-a))) x :=
      ContinuousAt.comp_of_eq (f := fun v : ℝ => m+(v-a)) (x := x) hOuter hInner rfl
    exact ((show ContinuousAt (fun _ : ℝ => c) x from continuousAt_const).mul hComp).continuousWithinAt
  have hG := continuous_margin_iff ht.1 ((S.continuous_mass ω).continuousOn.sub hPow)
  rw [S.survival_iff ω hE t ht]
  change (∀ v ∈ Icc a t, c*(m+(v-a))^(1+κ) < S.M v ω) ↔ _
  constructor
  · intro hAbove
    obtain ⟨n,hn⟩ := hG.mp fun v hv => sub_pos.mpr (hAbove v hv)
    refine ⟨n,fun i => ?_⟩
    change (1 : ℝ)/((n : ℝ)+1) ≤ mass ω (r i)-c*(m+(r i-a))^(1+κ)
    rw [hω i]
    exact hn i
  · rintro ⟨n,hn⟩ v hv
    apply sub_pos.mp (hG.mpr ⟨n,fun i => ?_⟩ v hv)
    change (1 : ℝ)/((n : ℝ)+1) ≤ S.M (r i) ω-c*(m+(r i-a))^(1+κ)
    rw [← hω i]
    exact hn i

end FrozenSelectedGrowthStop
end SBM
