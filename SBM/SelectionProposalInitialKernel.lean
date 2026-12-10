import SBM.SelectionLaplaceMoments
import SBM.SelectionFiniteKernelComparison
import SBM.PhysicalProposalInitialSlab

open MeasureTheory Set
open SBM.SelectionFiniteKernelComparison SBM.SelectionLaplaceMoments

namespace SBM.SelectionProposalInitialKernel

/-- The archived two inserted derivatives on the early macrobox have
the same concrete lower constant. The unperturbed potential has just
the screened atom. The second insertion can be at any site within one
macrobox radius of that atom. -/
theorem exists_mixed_macrobox_early_kernel_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : PhysicalBridgeDrivingLaw μ) :
    ∃ C > (0 : ℝ), ∀ {m c y : ℝ}, 0 < m → |y-c| ≤ Real.sqrt m →
      ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit (Real.sqrt m)⁻¹ c V →
      ∀ {r x : ℝ}, r ∈ Icc m (2*m) → |x-c| ≤ Real.sqrt m →
        C / Real.sqrt m ≤ kernelOn V 0 r c x ∧
        C / Real.sqrt m ≤ kernelOn V 0 r y x := by
  obtain ⟨C, hC, h⟩ := exists_finitePointSourceKilledHeatKernel_proposal_slab_lower W
  refine ⟨C, hC, ?_⟩
  intro m c y hm hy V hV r x hr hx
  let q := (Real.sqrt m)⁻¹
  have hq : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have htime : (q^2)⁻¹ = m := by simp [q, inv_pow, Real.sq_sqrt hm.le]
  have hspace : q⁻¹ = Real.sqrt m := inv_inv _
  have hr₀ : 0 < r := hm.trans_le hr.1
  have hnear {b : ℝ} (hb : |b-c| ≤ Real.sqrt m) :
      C / Real.sqrt m ≤ kernelOn V 0 r b x := by
    rw [kernelOn_eq le_rfl hr₀, div_eq_mul_inv]
    exact h hq hV (htime.trans_le hr.1)
      (hr.2.trans_eq (congrArg (2 * ·) htime.symm)) (hb.trans_eq hspace.symm) (hx.trans_eq hspace.symm)
  exact ⟨hnear (by simp), hnear hy⟩

/-- With the early factors supplied by the physical kernel, the only
spatial lower input to the tested macrobox integral is the late
propagator pairing. Coordinates are centered at the screened atom. -/
theorem exists_mixed_macrobox_integral_lower_of_late_pairing
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : PhysicalBridgeDrivingLaw μ) :
    ∃ C > (0 : ℝ), ∀ {m y ell cK t : ℝ}, 0 < m → |y| ≤ Real.sqrt m →
      2*m ≤ t → 0 ≤ cK → ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit (Real.sqrt m)⁻¹ 0 V →
      ∀ (K : ℝ × ℝ → ℝ),
      let D := fun p : ℝ × ℝ => kernelOn V 0 p.1 0 p.2
      let E := fun p : ℝ × ℝ => kernelOn V 0 p.1 y p.2
      IntegrableOn (fun p => K p * D p * E p) (Ioc 0 t ×ˢ (univ : Set ℝ))
        ((volume : Measure ℝ).prod volume) →
      (∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Ioc 0 t ×ˢ (univ : Set ℝ)),
        0 ≤ K p * D p * E p) →
      (∀ p ∈ Icc m (2*m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m), cK * m ^ ell ≤ K p) →
      2 * cK * C * C * (Real.sqrt m * m ^ ell) ≤
        ∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), K p * D p * E p ∂((volume : Measure ℝ).prod volume) := by
  obtain ⟨C, hC, h⟩ := exists_mixed_macrobox_early_kernel_lower W
  refine ⟨C, hC, ?_⟩
  intro m y ell cK t hm hy ht hcK V hV K D E hi hn hK
  have hb (p : ℝ × ℝ) (hp : p ∈ Icc m (2*m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m)) :
      C / Real.sqrt m ≤ D p ∧ C / Real.sqrt m ≤ E p :=
    h hm (by simpa only [sub_zero] using hy) hV hp.1
      (by simpa only [sub_zero] using abs_le.mpr hp.2)
  exact mixed_macrobox_integral_lower hm ht hC.le hC.le hcK D E K hi hn
    (fun p hp => (hb p hp).1) (fun p hp => (hb p hp).2) hK


/-- A nonnegative density with positive mass in a fixed compact interval
gives the required late pairing on the whole early macrobox. The power is
the principal exponent of the physical compact kernel theorem. -/
theorem exists_mixed_macrobox_late_pairing_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : PhysicalBridgeDrivingLaw μ) {d R : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2)
    (hR : 0 ≤ R) {f : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfR : 0 < ∫ x in Icc (-R) R, f x) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F, ∃ hFB : (∀ x, F x ∈ Icc 0 B),
      ∃ ell ∈ Ioo (1/2 : ℝ) 1,
      (∀ s : NNReal, ‖ouKilledL2Semigroup hF.measurable hFB s‖ = Real.exp (-ell * (s : ℝ))) ∧
      ∃ cK > (0 : ℝ), ∀ {m t : ℝ}, 0 < m → 8*m ≤ t → 1 ≤ t → t ≤ 2 →
        ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit (Real.sqrt m)⁻¹ 0 V →
        ∀ {r y : ℝ}, r ∈ Icc m (2*m) → |y| ≤ Real.sqrt m →
          cK * m^ell ≤ ∫ x, f x * kernelOn V r t y x := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hN, h⟩ :=
    exists_finitePointSourceKilledHeatKernel_compact_lower_of_drivingLaw W hd hd'
  obtain ⟨c, hc, hcomp⟩ := h R
  let A := c / Real.sqrt 2 * (1/2 : ℝ)^ell
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨B, hB, F, hF, hFB, ell, hell, hN, A * (∫ x in Icc (-R) R, f x),
    mul_pos hA hfR, ?_⟩
  intro m t hm hmt ht₁ ht₂ V hV r y hr hy
  let q := (Real.sqrt m)⁻¹
  have hq : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have htime : (q^2)⁻¹ = m := by simp [q, inv_pow, Real.sq_sqrt hm.le]
  have hr₀ : 0 < r := hm.trans_le hr.1
  have hrt : 4*r ≤ t := by linarith only [hr.2, hmt]
  have hrt' : r < t := by linarith only [hrt, hr₀]
  have ht₀ := zero_lt_one.trans_le ht₁
  have hell₀ : 0 ≤ ell := by linarith [hell.1]
  have hpow : m^ell * (1/2 : ℝ)^ell ≤ (r/t)^ell := by
    rw [← Real.mul_rpow hm.le (by norm_num : (0 : ℝ) ≤ 1/2)]
    apply Real.rpow_le_rpow (by positivity) _ hell₀
    apply (le_div_iff₀ ht₀).mpr
    calc
      (m * (1/2 : ℝ)) * t ≤ (m * (1/2 : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left ht₂ (by positivity)
      _ = m := by ring
      _ ≤ r := hr.1
  have hnorm : c / Real.sqrt 2 ≤ c / Real.sqrt t := by
    exact div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr ht₀) (Real.sqrt_le_sqrt ht₂)
  have hK (x : ℝ) := finitePointSourceKilledHeatKernel_mem_Icc_free hq.le hr₀.le hrt' hV y x
  have hbnd (x : ℝ) (hx : x ∈ Icc (-R) R) : A * m^ell ≤ kernelOn V r t y x := by
    rw [kernelOn_eq hr₀.le hrt']
    have hx' : |x| ≤ R * Real.sqrt t := (abs_le.mpr hx).trans
      (by simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht₁) hR)
    have hL := hcomp q hq hV (htime.trans_le hr.1)
      (hr.2.trans_eq (congrArg (2 * ·) htime.symm)) hrt (by simpa [q] using hy) hx'
    calc
      A * m^ell = (c / Real.sqrt 2) * (m^ell * (1/2 : ℝ)^ell) := by dsimp [A]; ring
      _ ≤ (c / Real.sqrt t) * (r/t)^ell :=
        mul_le_mul hnorm hpow (by positivity) (by positivity)
      _ ≤ _ := hL
  have hKm : Measurable (fun x => kernelOn V r t y x) := by
    simp only [kernelOn_eq hr₀.le hrt']
    exact (measurable_finitePointSourceKilledHeatKernel_joint hq.le hr₀.le hV).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hi : Integrable (fun x => f x * kernelOn V r t y x) := by
    apply (hf.const_mul (heatKernel (t-r) 0)).mono' (hf.aestronglyMeasurable.mul hKm.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖f x * kernelOn V r t y x‖ ≤ heatKernel (t-r) 0 * f x
      rw [kernelOn_eq hr₀.le hrt', Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hf₀ x) (hK x).1), mul_comm (heatKernel (t-r) 0)]
      exact mul_le_mul_of_nonneg_left ((hK x).2.trans (heatKernel_le_at_zero (sub_pos.mpr hrt') _)) (hf₀ x)
  calc
    (A * (∫ x in Icc (-R) R, f x)) * m^ell =
        ∫ x in Icc (-R) R, f x * (A * m^ell) := by rw [integral_mul_const]; ring
    _ ≤ ∫ x in Icc (-R) R, f x * kernelOn V r t y x :=
      setIntegral_mono_on (hf.mul_const _).integrableOn hi.integrableOn measurableSet_Icc
        (fun x hx => mul_le_mul_of_nonneg_left (hbnd x hx) (hf₀ x))
    _ ≤ ∫ x, f x * kernelOn V r t y x := by
      refine setIntegral_le_integral hi (ae_of_all _ fun x => ?_)
      change 0 ≤ f x * kernelOn V r t y x
      rw [kernelOn_eq hr₀.le hrt']
      exact mul_nonneg (hf₀ x) (hK x).1

end SBM.SelectionProposalInitialKernel
