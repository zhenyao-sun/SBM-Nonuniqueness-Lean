import SBM.SelectionProposalCommonExponent
import SBM.SelectionNormalizerMoment
import SBM.FiniteAtomicProposalKernelBounds

open MeasureTheory Set
open scoped BigOperators

namespace SBM.SelectionProposalPhysicalMoments

open SBM SBM.SelectionFinitePointMild SBM.SelectionFiniteKernelComparison
open SBM.SelectionSemigroupPairing SBM.SelectionStrengthDerivative
open SBM.SelectionNormalizerMoment SBM.SelectionScreenedVariance SBM.SelectionLimit

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {ι : Type*} [Fintype ι]

private theorem single_comp {q c : ℝ} (hq : 0 ≤ q)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V) {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (x : ℝ) :
    kernelOn V 0 t c x = ∫ y, kernelOn V r t y x * kernelOn V 0 r c y := by
  let Vs := heatCoordinateShift 0 c V
  have hVs : IsPointSourceLimit q 0 Vs := by simpa only [sub_self] using hV.spatial_shift c
  have hs (a s y w : ℝ) :
      finitePointSourceKilledHeatKernel Vs a s y w = finitePointSourceKilledHeatKernel V a s (y+c) (w+c) := by
    simpa only [Vs, add_zero] using finitePointSourceKilledHeatKernel_coordinate_shift V 0 c a s y w
  have h := finitePointSourceKilledHeatKernel_comp hq le_rfl hr hrt hVs 0 (x-c)
  simp only [hs, zero_add, sub_add_cancel] at h
  simp only [kernelOn_eq le_rfl (hr.trans hrt), kernelOn_eq le_rfl hr, kernelOn_eq hr.le hrt]
  rw [h]
  exact integral_add_right_eq_self (fun y => finitePointSourceKilledHeatKernel V r t y x *
    finitePointSourceKilledHeatKernel V 0 r c y) c

private theorem atomic_cap {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    V (r,x) ∈ Icc 0 (((∑ i, m i)*kernelConstant) * (Real.sqrt r)⁻¹) := by
  refine ⟨(hV.2.1 r hr x).1, ((hV.2.1 r hr x).2.1.trans (finiteHeat_le_zero hm hr x)).trans_eq ?_⟩
  rw [finiteHeat_kernel_zero_invSqrt hr, mul_assoc]
  rfl

private theorem physical_kernel_order (W : PhysicalBridgeDrivingLaw ν)
    {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {v : ℝ × ℝ → ℝ} (hv : Measurable v)
    (hdom : ∀ r > 0, ∀ x, 0 ≤ v (r,x) ∧ v (r,x) ≤ V (r,x))
    {r t : ℝ} (hr : 0 ≤ r) (ht : r < t) (y x : ℝ) :
    0 ≤ kernelOn V r t y x ∧ kernelOn V r t y x ≤ kernelOn v r t y x := by
  simp only [kernelOn_eq hr ht]
  exact finitePointSourceKilledHeatKernel_antitone_potential W hv hV.1 ht
    (((integrableOn_invSqrt_pos (hr.trans ht.le)).mono_set (Ioo_subset_Ioo_left hr)).const_mul
      ((∑ i, m i)*kernelConstant))
    (fun s hs x => (hdom s (hr.trans_lt hs.1) x).1)
    (fun s hs x => (hdom s (hr.trans_lt hs.1) x).2)
    (fun s hs x => (atomic_cap hm hV (hr.trans_lt hs.1) x).2) y x

private theorem atomic_kernel_measurable (W : PhysicalBridgeDrivingLaw ν)
    {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {σ : Type*} [MeasurableSpace σ] {r s y x : σ → ℝ}
    (hr : Measurable r) (hs : Measurable s) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p => kernelOn V (r p) (s p) (y p) (x p)) :=
  measurable_kernelOn W hV.1 (fun _ hr x =>
    (abs_of_nonneg (atomic_cap hm hV hr x).1).trans_le (atomic_cap hm hV hr x).2) hr hs hy hx

private theorem single_kernel_measurable (W : PhysicalBridgeDrivingLaw ν)
    {q c : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q c v)
    {σ : Type*} [MeasurableSpace σ] {r s y x : σ → ℝ}
    (hr : Measurable r) (hs : Measurable s) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p => kernelOn v (r p) (s p) (y p) (x p)) := by
  refine measurable_kernelOn W hv.1 (B := q*kernelConstant) ?_ hr hs hy hx
  intro r hr x
  rw [abs_of_nonneg (hv.2.1 r hr x).1, mul_assoc]
  change v (r,x) ≤ q * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹)
  rw [← finiteHeat_kernel_zero_invSqrt hr]
  exact (hv.2.1 r hr x).2.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq)

private theorem single_kernel_bound {q c : ℝ} (hq : 0 ≤ q)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q c v) {r t : ℝ}
    (hr : 0 ≤ r) (ht : r < t) (y x : ℝ) :
    0 ≤ kernelOn v r t y x ∧ kernelOn v r t y x ≤ heatKernel (t-r) (x-y) := by
  rw [kernelOn_eq hr ht]
  have hShift : IsPointSourceLimit q 0 (heatCoordinateShift 0 c v) := by
    simpa only [sub_self] using hv.spatial_shift c
  have h := finitePointSourceKilledHeatKernel_mem_Icc_free hq hr ht hShift (y-c) (x-c)
  rw [finitePointSourceKilledHeatKernel_coordinate_shift, add_zero, add_zero,
    sub_add_cancel, sub_add_cancel, sub_sub_sub_cancel_right] at h
  exact h

private theorem centered_scale {q t ell C x c : ℝ} (hq : 0 < q) (ht : 0 < t) (hC : 0 ≤ C)
    {d : ℝ} (hd : d ≤ C * t ^ (-(1/2 : ℝ)) * min 1 ((q^2*t)^(-ell)) *
      Real.exp (-((1/3) * (x-c)^2/t))) :
    q^(2*ell) * d ≤ C * t ^ (-(1/2 : ℝ)-ell) * Real.exp (-((1/3) * (x-c)^2/t)) := by
  have hQ : 0 < q^(2*ell) := Real.rpow_pos_of_pos hq _
  have hc : q^(2*ell) * (q^2*t)^(-ell) = t^(-ell) := by
    rw [Real.mul_rpow (sq_nonneg q) ht.le, ← Real.rpow_natCast_mul hq.le]
    norm_num
    rw [Real.rpow_neg hq.le, ← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
  calc
    _ ≤ q^(2*ell) * (C * t ^ (-(1/2 : ℝ)) * (q^2*t)^(-ell) *
      Real.exp (-((1/3) * (x-c)^2/t))) :=
      mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (mul_nonneg hC (Real.rpow_nonneg ht.le _))) (Real.exp_pos _).le)) hQ.le
    _ = C * (t ^ (-(1/2 : ℝ)) * (q^(2*ell) * (q^2*t)^(-ell))) *
      Real.exp (-((1/3) * (x-c)^2/t)) := by ring
    _ = _ := by simp only [hc, ← Real.rpow_add ht, sub_eq_add_neg]

private theorem atomic_tested_mass_upper (W : PhysicalBridgeDrivingLaw ν)
    {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {v : ℝ × ℝ → ℝ} {q c ell C r t : ℝ} (hq : 0 < q) (hell : 0 ≤ ell) (hC : 0 ≤ C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hv : IsPointSourceLimit q c v)
    (hdom : ∀ r > 0, ∀ x, 0 ≤ v (r,x) ∧ v (r,x) ≤ V (r,x))
    (ht : 1 ≤ t) (hr : r ∈ Ioo 0 t) {f : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x) :
    q^(2*ell) * (∫ y, adjointPair f (fun x y => kernelOn V r t y x) y * kernelOn V 0 r c y) ≤
      C * (∫ x, f x) := by
  have ht₀ := hr.1.trans hr.2
  let S := fun x y => kernelOn v r t y x
  let d := fun y => kernelOn v 0 r c y
  have hmS : Measurable (fun p : ℝ × ℝ => S p.1 p.2) :=
    single_kernel_measurable W hq.le hv measurable_const measurable_const measurable_snd measurable_fst
  have hmd : Measurable d :=
    single_kernel_measurable W hq.le hv measurable_const measurable_const measurable_const measurable_id
  have hd : Integrable d :=
    integrable_of_gaussian_bound (x := c) (C := 1) hr.1 hmd (fun y => by
      rw [one_mul, ← heatKernel_neg r (c-y), neg_sub]
      simpa only [d, sub_zero] using single_kernel_bound hq.le hv le_rfl hr.1 c y)
  obtain ⟨hi, _, he⟩ := adjointPair_fubini (sub_pos.mpr hr.2) hf hd hmS
    (fun x y => single_kernel_bound hq.le hv hr.1.le hr.2 y x)
  have heq : (∫ y, adjointPair f S y * d y) = ∫ x, f x * kernelOn v 0 t c x := by
    rw [he]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (f x * ·)
      (single_comp hq.le hv hr.1 hr.2 x).symm)
  have hsmall (y : ℝ) : 0 ≤ kernelOn V 0 r c y ∧ kernelOn V 0 r c y ≤ d y :=
    physical_kernel_order W hm hV hv.1 hdom le_rfl hr.1 c y
  have hbig (y x : ℝ) : 0 ≤ kernelOn V r t y x ∧ kernelOn V r t y x ≤ S x y :=
    physical_kernel_order W hm hV hv.1 hdom hr.1.le hr.2 y x
  have hP (y : ℝ) :
      0 ≤ adjointPair f (fun x y => kernelOn V r t y x) y ∧
      adjointPair f (fun x y => kernelOn V r t y x) y ≤ adjointPair f S y := by
    refine ⟨integral_nonneg fun x => mul_nonneg (hf₀ x) (hbig y x).1, ?_⟩
    unfold adjointPair
    have hS (x : ℝ) := single_kernel_bound hq.le hv hr.1.le hr.2 y x
    have hSi : Integrable (fun x => f x * S x y) := by
      refine (hf.mul_const (heatKernel (t-r) 0)).mono'
        (hf.aestronglyMeasurable.mul ((hmS.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable) ?_
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hf₀ x) (hS x).1)]
        exact mul_le_mul_of_nonneg_left ((hS x).2.trans (heatKernel_le_at_zero (sub_pos.mpr hr.2) _)) (hf₀ x)
    exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hf₀ x) (hbig y x).1)
      hSi (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (hbig y x).2 (hf₀ x))
  refine (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun y => mul_nonneg (hP y).1 (hsmall y).1) hi
    (ae_of_all _ fun y => mul_le_mul (hP y).2 (hsmall y).2 (hsmall y).1
      ((hP y).1.trans (hP y).2))) (Real.rpow_nonneg hq.le _)).trans ?_
  rw [heq]
  exact (SelectionMixedUpper.centered_terminal_pair_le (x := c) (c := 1/3)
    hq hell ht hC (by norm_num) hf hf₀
    (single_kernel_measurable W hq.le hv measurable_const measurable_const measurable_const measurable_id)
    (fun x => ⟨(single_kernel_bound hq.le hv le_rfl ht₀ c x).1, hEnv.centered hq ht₀ hv x⟩)).2

set_option maxHeartbeats 750000 in
/-- Same-time joint density bound from the actual mixed atomic Laplace
identity. A surviving factor after the spatial split is propagated
using the corresponding single-atom dominating kernel. -/
theorem physical_atomic_two_point_upper [DecidableEq ι] (W : PhysicalBridgeDrivingLaw ν)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : 0 ≤ᵐ[μ] X) (hY₀ : 0 ≤ᵐ[μ] Y)
    (hXi : Integrable X μ) (hXY : Integrable (fun w => X w * Y w) μ)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {i j : ι} (hij : i ≠ j)
    (hz : z i ≠ z j) {q t ell C : ℝ} (hq : 0 < q) (ht : 1 ≤ t)
    (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 ≤ C) (hEnv : PhysicalSingleProposalEnvelope ell C)
    {U : ℝ → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ r ≥ 0, ∀ s ≥ 0, IsFinitePointLimit (Function.update (Function.update m i r) j s) z (U r s))
    {f : ℝ → ℝ} (hf : Integrable f) (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B)
    (hLap : ∀ r ≥ q, ∀ s ≥ q, (∫ w, Real.exp (-(r*X w+s*Y w)) ∂μ) =
      Real.exp (-(∫ x, f x * U r s (t,x)))) :
    let L := fun x => q^(2*ell) * x * Real.exp (-(q*x))
    let P := C * (∫ x, f x)
    let M := 1/((1/12 : ℝ)*(3/2-ell)) + 1/(ell-1/2)
    (∫ w, L (X w) * L (Y w) ∂μ) ≤ P*P + (C*(P+P)*M) * |z j-z i|^(1-2*ell) := by
  let V := U q q
  let mass := Function.update (Function.update m i q) j q
  have hmass (k : ι) : 0 ≤ mass k := by
    by_cases hk : k = j
    · subst k; simp [mass, hq.le]
    by_cases hi : k = i
    · subst k; simp [mass, Function.update_of_ne hk, hq.le]
    · simpa [mass, Function.update_of_ne hk, Function.update_of_ne hi] using hm k
  have hVi : mass i = q := by simp [mass, Function.update_of_ne hij]
  have hVj : mass j = q := Function.update_self ..
  have hV : IsFinitePointLimit mass z V := hU q hq.le q hq.le
  let Q := q^(2*ell)
  let P := C * (∫ x, f x)
  let M := 1/((1/12 : ℝ)*(3/2-ell)) + 1/(ell-1/2)
  let K := fun r x y => kernelOn V r t y x
  let D := fun r y => kernelOn V 0 r (z i) y
  let E := fun r y => kernelOn V 0 r (z j) y
  let H := fun r y => adjointPair f (K r) y
  let I := fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2
  let A := fun r => ∫ y, I (r,y)
  have hQ : 0 ≤ Q := Real.rpow_nonneg hq.le _
  have hP : 0 ≤ P := mul_nonneg hC (integral_nonneg hf₀)
  have ht₀ := zero_lt_one.trans_le ht
  obtain ⟨hi, hEq⟩ := atomic_mixed_laplace_identity (m := m) (i := i) (j := j) (a := q) (b := q)
    (U := U) W hX hY hX₀ hY₀ hXi hXY hm hij ht₀ hq.le hq.le hU hf hfm hf₀ hfB hLap
  have hi' : Integrable I (sourceMeasure t) := hi
  have hA : Integrable A (volume.restrict (Ioc 0 t)) := hi'.integral_prod_left
  have hAi : (∫ p, I p ∂sourceMeasure t) = ∫ r in Ioc 0 t, A r :=
    integral_prod I hi'
  have hk (r s y x : ℝ) (hr : 0 ≤ r) (hs : r < s) :
      0 ≤ kernelOn V r s y x ∧ kernelOn V r s y x ≤ heatKernel (s-r) (x-y) := by
    rw [kernelOn_eq hr hs]
    exact finitePoint_kernel_mem_Icc_free W hmass hV hr hs y x
  have hcut : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 t), r ∈ Ioo 0 t := by
    rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t))]
    exact ae_restrict_mem measurableSet_Ioo
  have hH₀ (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) : 0 ≤ H r y :=
    integral_nonneg fun x => mul_nonneg (hf₀ x) (hk r t y x hr.1.le hr.2).1
  have hAident (r : ℝ) (hr : r ∈ Ioo 0 t) : A r = ∫ y, H r y * D r y * E r y := by
    simp only [A, I, semigroupWeight, if_neg hr.2.ne, H]
  have hA₀ : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 t), 0 ≤ A r := hcut.mono fun r hr => by
    rw [hAident r hr]
    exact integral_nonneg fun y => mul_nonneg (mul_nonneg (hH₀ r hr y)
      (hk 0 r (z i) y le_rfl hr.1).1) (hk 0 r (z j) y le_rfl hr.1).1
  have hI (r : ℝ) (hr : r ∈ Ioo 0 t) (k : ι) :
      Integrable (fun y => H r y * kernelOn V 0 r (z k) y) := by
    have hKm : Measurable (fun p : ℝ × ℝ => K r p.1 p.2) :=
      atomic_kernel_measurable W hmass hV measurable_const measurable_const measurable_snd measurable_fst
    have hDk : Integrable (fun y => kernelOn V 0 r (z k) y) :=
      integrable_of_gaussian_bound (x := z k) (C := 1) hr.1
        (atomic_kernel_measurable W hmass hV measurable_const measurable_const measurable_const measurable_id)
        (fun y => by
          rw [one_mul, ← heatKernel_neg r (z k-y), neg_sub]
          simpa only [sub_zero] using hk 0 r (z k) y le_rfl hr.1)
    exact (adjointPair_fubini (sub_pos.mpr hr.2) hf hDk hKm
      (fun x y => hk r t y x hr.1.le hr.2)).1
  have hAtom (k : ι) (hkq : mass k = q) :
      (Q * (∫ x, f x * kernelOn V 0 t (z k) x) ≤ P) ∧
      (∀ r > 0, ∀ y, Q * kernelOn V 0 r (z k) y ≤ C * r ^ (-(1/2 : ℝ)-ell) *
        Real.exp (-((1/3) * (y-z k)^2/r))) ∧
      (∀ r ∈ Ioo 0 t, Q * (∫ y, H r y * kernelOn V 0 r (z k) y) ≤ P) := by
    obtain ⟨v, hv, hdom⟩ := hV.exists_dominated_pointSource hmass k
    rw [hkq] at hv
    have hDom (r : ℝ) (hr : 0 < r) (x : ℝ) := And.intro (hv.2.1 r hr x).1 (hdom r hr x)
    have horder (r : ℝ) (hr : 0 < r) (y : ℝ) :=
      physical_kernel_order W hmass hV hv.1 hDom le_rfl hr (z k) y
    have hGauss (r : ℝ) (hr : 0 < r) (y : ℝ) :=
      (horder r hr y).2.trans (hEnv.centered hq hr hv y)
    refine ⟨?_, fun r hr y => centered_scale hq hr hC (hGauss r hr y), ?_⟩
    · have hMeas := atomic_kernel_measurable W hmass hV
        (r := fun _ : ℝ => 0) (s := fun _ => t) (y := fun _ => z k) (x := id)
        measurable_const measurable_const measurable_const measurable_id
      exact (SelectionMixedUpper.centered_terminal_pair_le (x := z k) (c := 1/3)
        hq (by linarith [hell.1]) ht hC (by norm_num) hf hf₀ hMeas
        (fun x => ⟨(horder t ht₀ x).1, hGauss t ht₀ x⟩)).2
    · intro r hr
      exact atomic_tested_mass_upper W hmass hV hq (by linarith [hell.1]) hC hEnv hv
        hDom ht hr hf hf₀
  obtain ⟨hTi,hGi,hPi⟩ := hAtom i hVi
  obtain ⟨hTj,hGj,hPj⟩ := hAtom j hVj
  have hd : 0 < |z j-z i| := abs_pos.mpr (sub_ne_zero.mpr hz.symm)
  have htime (r : ℝ) (hr : r ∈ Ioo 0 t) :
      Q^2 * A r ≤ (C*(P+P)) *
        (r ^ (-(1/2 : ℝ)-ell) * Real.exp (-((1/12) * |z j-z i|^2/r))) := by
    rw [hAident r hr]
    have h := scaled_sensitivity_envelope hq hr.1 hC (show 0 ≤ (1/3 : ℝ) by norm_num)
      (H r) (D r) (E r) (hH₀ r hr)
      (fun y => (hk 0 r (z i) y le_rfl hr.1).1) (fun y => (hk 0 r (z j) y le_rfl hr.1).1)
      (hGi r hr.1) (hGj r hr.1) (hI r hr i) (hI r hr j) rfl rfl
    have he : (1/3 : ℝ) / 4 = 1/12 := by norm_num
    rw [he, abs_sub_comm (z i)] at h
    let A := r ^ (-(1/2 : ℝ)-ell) * Real.exp (-((1/12) * |z j-z i|^2/r))
    have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.exp_pos _).le
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (hPi r hr) (hPj r hr)) hC) hA
    refine le_trans ?_ hh
    simpa only [A, mul_assoc] using h
  obtain ⟨hJ,hJB⟩ := time_gaussian_rpow_bound (t := t) hell.1 hell.2 (by norm_num : 0 < (1/12 : ℝ)) hd
  have hAB : Q^2 * (∫ r in Ioc 0 t, A r) ≤ C*(P+P)*M * |z j-z i|^(1-2*ell) := by
    rw [← integral_const_mul]
    refine (integral_mono_ae (hA.const_mul _) (hJ.const_mul (C*(P+P))) (hcut.mono htime)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hJB (by positivity)).trans_eq (by dsimp [M]; ring)
  have hLog₀ : 0 ≤ ∫ x, f x * V (t,x) := integral_nonneg fun x => mul_nonneg (hf₀ x) (hV.2.1 _ ht₀ x).1
  have hDi : 0 ≤ ∫ x, f x * D t x := integral_nonneg fun x => mul_nonneg (hf₀ x) (hk 0 t (z i) x le_rfl ht₀).1
  have hDj : 0 ≤ ∫ x, f x * E t x := integral_nonneg fun x => mul_nonneg (hf₀ x) (hk 0 t (z j) x le_rfl ht₀).1
  change (∫ w, (Q*X w*Real.exp (-(q*X w))) * (Q*Y w*Real.exp (-(q*Y w))) ∂μ) ≤ _
  calc
    _ = Q^2 * (∫ w, X w * Y w * Real.exp (-(q*X w+q*Y w)) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by dsimp only; rw [neg_add, Real.exp_add]; ring
    _ = Q^2 * (Real.exp (-(∫ x, f x * V (t,x))) *
      ((∫ x, f x * D t x) * (∫ x, f x * E t x) + ∫ r in Ioc 0 t, A r)) := by
      rw [hEq, ← hAi]
    _ ≤ Q^2 * ((∫ x, f x * D t x) * (∫ x, f x * E t x) + ∫ r in Ioc 0 t, A r) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (add_nonneg (mul_nonneg hDi hDj) (integral_nonneg_of_ae hA₀))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hLog₀))) (sq_nonneg _)
    _ = (Q*(∫ x, f x * D t x)) * (Q*(∫ x, f x * E t x)) +
      Q^2 * (∫ r in Ioc 0 t, A r) := by ring
    _ ≤ _ := add_le_add (mul_le_mul hTi hTj (mul_nonneg hQ hDj) hP) hAB

set_option maxHeartbeats 650000 in
/-- The normalizer has a uniform second moment under the actual
two-atom Laplace identities and the field's first and product moments. -/
theorem physical_proposal_normalizer_second_moment (W : PhysicalBridgeDrivingLaw ν)
    [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]
    {ρ : Measure WeightedProfile} [IsFiniteMeasure ρ]
    {q t ell C : ℝ} (hq : 0 < q) (ht : 1 ≤ t)
    (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 ≤ C) (hEnv : PhysicalSingleProposalEnvelope ell C)
    {f : ℝ → ℝ} (hf : Integrable f) (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B)
    (hXi : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun w => fieldValue w x) ρ)
    (hXY : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, x ≠ y →
      Integrable (fun w => fieldValue w x * fieldValue w y) ρ)
    {U : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ x y r, 0 ≤ r → ∀ s ≥ 0, IsFinitePointLimit
      (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s)
      (fun b => if b then y else x) (U x y r s))
    (hLap : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, x ≠ y →
      ∀ r ≥ q, ∀ s ≥ q, (∫ w, Real.exp (-(r * fieldValue w x + s * fieldValue w y)) ∂ρ) =
        Real.exp (-(∫ z, f z * U x y r s (t,z)))) :
    let P := C * (∫ z, f z)
    let M := 1/((1/12 : ℝ)*(3/2-ell)) + 1/(ell-1/2)
    (∫ w, densityNormalizer q ell w ^ 2 ∂ρ) ≤
      4*(P*P) + 4*(C*(P+P)*M)*((2 : ℝ)^(2-2*ell)/(2-2*ell)) := by
  let P := C * (∫ z, f z)
  let M := 1/((1/12 : ℝ)*(3/2-ell)) + 1/(ell-1/2)
  have hP : 0 ≤ P := mul_nonneg hC (integral_nonneg hf₀)
  have hM : 0 ≤ M := by
    have h₁ : 0 < 3/2 - ell := by linarith [hell.2]
    have h₂ := sub_pos.mpr hell.1
    dsimp [M]
    positivity
  refine densityNormalizer_second_moment (Q := ρ) (q := q) (ell := ell) (A := P*P)
    (B := C*(P+P)*M) hq hell.2 (by positivity) ?_
  intro x hx y hy hxy
  have hm (z : ℝ) : Measurable (fun w : WeightedProfile => fieldValue w z) :=
    (continuous_fieldValue.comp (continuous_id.prodMk continuous_const)).measurable
  have hu (r : ℝ) (hr : 0 ≤ r) (s : ℝ) (hs : 0 ≤ s) := hU x y r hr s hs
  have h := physical_atomic_two_point_upper (Ω := WeightedProfile) (μ := ρ)
    (X := fun w => fieldValue w x) (Y := fun w => fieldValue w y)
    (i := false) (j := true) (m := fun _ : Bool => (0 : ℝ)) (q := q) (t := t)
    (U := U x y) (z := fun b : Bool => if b then y else x) W (hm x) (hm y)
    (ae_of_all _ fun w => fieldValue_nonneg w x) (ae_of_all _ fun w => fieldValue_nonneg w y)
    (hXi x hx) (hXY x hx y hy hxy) (fun _ => le_rfl) (by decide)
    (by simpa only [if_true, Bool.false_eq_true, if_false] using hxy)
    hq ht hell hC hEnv hu hf hfm hf₀ hfB (hLap x hx y hy hxy)
  simpa only [baseDensity, neg_mul, if_true, Bool.false_eq_true, if_false] using h

end SBM.SelectionProposalPhysicalMoments
