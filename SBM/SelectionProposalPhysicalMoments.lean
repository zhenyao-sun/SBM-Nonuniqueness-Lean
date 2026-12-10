import SBM.SelectionFiniteKernelVariation
import SBM.SelectionLaplaceMoments
import SBM.PhysicalProposalKernelEstimates
import SBM.FinitePointSourceHeatComposition
import SBM.PhysicalPointSourceTranslation

open MeasureTheory Set
open scoped BigOperators

namespace SBM.SelectionProposalPhysicalMoments

open SBM.SelectionFinitePointMild SBM.SelectionFinitePointStrength
open SBM.SelectionFiniteKernelComparison SBM.SelectionFiniteKernelVariation
open SBM.SelectionStrengthDerivative SBM.SelectionSemigroupPairing
open SBM.SelectionScreenedVariance SBM.SelectionLaplaceMoments

variable {ι : Type*} [Fintype ι]
variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

private theorem measurable_atomicKernel (W : PhysicalBridgeDrivingLaw ν)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {σ : Type*} [MeasurableSpace σ] {a t y x : σ → ℝ}
    (ha : Measurable a) (ht : Measurable t) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p => kernelOn V (a p) (t p) (y p) (x p)) := by
  refine measurable_kernelOn W hV.1 (B := (∑ k, m k)*kernelConstant) ?_ ha ht hy hx
  intro t ht x
  rw [abs_of_nonneg (hV.2.1 t ht x).1, mul_assoc]
  change V (t,x) ≤ (∑ k, m k) * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹)
  rw [← finiteHeat_kernel_zero_invSqrt ht]
  exact (hV.2.1 t ht x).2.1.trans (finiteHeat_le_zero hm ht x)

private theorem atomicKernel_bound (W : PhysicalBridgeDrivingLaw ν)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {V : ℝ × ℝ → ℝ} (hV : IsFinitePointLimit m z V)
    {a t : ℝ} (ha : 0 ≤ a) (ht : a < t) (y x : ℝ) :
    0 ≤ kernelOn V a t y x ∧ kernelOn V a t y x ≤ heatKernel (t-a) (x-y) := by
  rw [kernelOn_eq ha ht]
  exact finitePoint_kernel_mem_Icc_free W hm hV ha ht y x

private noncomputable def sliceL1 (g : ℝ → ℝ) : ℝ →₁[(volume : Measure ℝ)] ℝ := by
  classical
  exact if h : Integrable g volume then h.toL1 g else 0

private theorem sliceL1_ae {g : ℝ → ℝ} (hg : Integrable g) :
    (sliceL1 g : ℝ → ℝ) =ᵐ[volume] g := by
  classical
  simpa only [sliceL1, dif_pos hg] using hg.coeFn_toL1

private theorem tested_of_l1 {f : ℝ → ℝ} (hfm : Measurable f) {B : ℝ}
    (hfB : ∀ x, ‖f x‖ ≤ B)
    {S : Set ℝ} {a : ℝ} {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ}
    {M : ℝ →₁[(volume : Measure ℝ)] ℝ}
    {v : ℝ → ℝ → ℝ} {D : ℝ → ℝ}
    (ha : a ∈ S) (hP : HasDerivWithinAt P M S a)
    (hv : ∀ r ∈ S, (P r : ℝ → ℝ) =ᵐ[volume] v r)
    (hD : (M : ℝ → ℝ) =ᵐ[volume] D) :
    HasDerivWithinAt (fun r => ∫ x, f x * v r x) (∫ x, f x * D x) S a := by
  have h := (testL1 hfm hfB).hasFDerivAt.comp_hasDerivWithinAt a hP
  have he : testL1 hfm hfB M = ∫ x, f x * D x := by
    rw [testL1_apply]
    exact integral_congr_ae (hD.mono fun x hx => congrArg (f x * ·) hx)
  rw [he] at h
  refine h.congr_of_mem (fun r hr => ?_) ha

  simp only [Function.comp_apply, testL1_apply]
  exact integral_congr_ae ((hv r hr).mono fun x hx => congrArg (f x * ·) hx.symm)

private theorem tested_atomic_strength [DecidableEq ι]
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) (j : ι) {t q : ℝ}
    (ht : 0 < t) (hq : 0 ≤ q)
    {U : ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ h ≥ 0, IsFinitePointLimit (Function.update m j h) z (U h))
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    HasDerivWithinAt (fun r => ∫ x, f x * U r (t,x))
      (∫ x, f x * kernelOn (U q) 0 t (z j) x) (Ici 0) q := by
  let P := fun r => sliceL1 (fun x => U r (t,x))
  have hP (r : ℝ) (hr : 0 ≤ r) : (P r : ℝ → ℝ) =ᵐ[volume] fun x => U r (t,x) :=
    sliceL1_ae ((hU r hr).integrable_slice ht)
  obtain ⟨M, hM, hD⟩ := finitePointLimit_hasDerivWithinAt_strength hm j hq ht hU hP
  simp only [kernelOn_eq le_rfl ht]
  exact tested_of_l1 hf hB hq hM hP hD

private theorem integrated_test_pair {t xi xj : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hfm : Measurable f) {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B)
    {K : ℝ → ℝ → ℝ → ℝ} {D E : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hEm : Measurable (fun p : ℝ × ℝ => E p.1 p.2))
    (hK : ∀ r ∈ Ioo 0 t, ∀ x y, 0 ≤ K r x y ∧ K r x y ≤ heatKernel (t-r) (x-y))
    (hD : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ D r y ∧ D r y ≤ heatKernel r (y-xi))
    (hE : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ E r y ∧ E r y ≤ heatKernel r (y-xj)) :
    Integrable (fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2) (sourceMeasure t) := by
  let A := fun p : (ℝ × ℝ) × ℝ => f p.2 * kernelSource K E D p
  have h := integrable_kernelSource ht hKm hEm hDm hK hE hD
  have hi : Integrable A ((sourceMeasure t).prod volume) := by
    refine (h.norm.const_mul B).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (hfm.comp measurable_snd).aestronglyMeasurable.mul h.aestronglyMeasurable
    · rw [show A p = f p.2 * kernelSource K E D p from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hfB _) (norm_nonneg _)
  apply hi.integral_prod_left.congr
  have hr : ∀ᵐ p : ℝ × ℝ ∂sourceMeasure t, p.1 ∈ Ioo 0 t := by
    unfold sourceMeasure
    apply Measure.quasiMeasurePreserving_fst.ae
    rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t))]
    exact ae_restrict_mem measurableSet_Ioo
  exact hr.mono fun p hp => by
    simp only [A, kernelSource, semigroupWeight, if_neg hp.2.ne, adjointPair, ← mul_assoc, integral_mul_const]
    ring

private theorem atomic_tested_mixed [DecidableEq ι]
    (W : PhysicalBridgeDrivingLaw ν) {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) (i j : ι)
    {t : ℝ} (ht : 0 < t) {U : ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ h ≥ -(m j), IsFinitePointLimit (Function.update m j (m j+h)) z (U h))
    {f : ℝ → ℝ} (hf : Integrable f) (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B) :
    let K := fun r x y => kernelOn (U 0) r t y x
    let D := fun r y => kernelOn (U 0) 0 r (z i) y
    let E := fun r y => kernelOn (U 0) 0 r (z j) y
    Integrable (fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2) (sourceMeasure t) ∧
    HasDerivWithinAt (fun h => ∫ x, f x * kernelOn (U h) 0 t (z i) x)
      (-(∫ p : ℝ × ℝ, semigroupWeight t f K D p.1 p.2 * E p.1 p.2 ∂sourceMeasure t))
        (Ici (-(m j))) 0 := by
  let K := fun r x y => kernelOn (U 0) r t y x
  let D := fun r y => kernelOn (U 0) 0 r (z i) y
  let E := fun r y => kernelOn (U 0) 0 r (z j) y
  have hbase : IsFinitePointLimit m z (U 0) :=
    by simpa only [add_zero, Function.update_eq_self] using hU 0 (neg_nonpos.mpr (hm j))
  have hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) :=
    measurable_atomicKernel W hm hbase measurable_fst measurable_const measurable_snd.snd measurable_snd.fst
  have hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2) :=
    measurable_atomicKernel W hm hbase measurable_const measurable_fst measurable_const measurable_snd
  have hEm : Measurable (fun p : ℝ × ℝ => E p.1 p.2) :=
    measurable_atomicKernel W hm hbase measurable_const measurable_fst measurable_const measurable_snd
  have hK (r : ℝ) (hr : r ∈ Ioo 0 t) (x y : ℝ) :
      0 ≤ K r x y ∧ K r x y ≤ heatKernel (t-r) (x-y) :=
    atomicKernel_bound W hm hbase hr.1.le hr.2 y x
  have hD (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) :
      0 ≤ D r y ∧ D r y ≤ heatKernel r (y-z i) := by
    simpa only [D, sub_zero] using atomicKernel_bound W hm hbase le_rfl hr.1 (z i) y
  have hE (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) :
      0 ≤ E r y ∧ E r y ≤ heatKernel r (y-z j) := by
    simpa only [E, sub_zero] using atomicKernel_bound W hm hbase le_rfl hr.1 (z j) y
  have hpair := integrated_test_pair ht hfm hfB hKm hDm hEm hK hD hE
  refine ⟨hpair, ?_⟩
  let P := fun h => sliceL1 (fun x => kernelOn (U h) 0 t (z i) x)
  have hP (h : ℝ) (hh : -(m j) ≤ h) :
      (P h : ℝ → ℝ) =ᵐ[volume] fun x => kernelOn (U h) 0 t (z i) x := by
    have hmh (k : ι) : 0 ≤ Function.update m j (m j+h) k := by
      by_cases hk : k = j
      · subst k
        simpa using (show 0 ≤ m j+h by linarith)
      · simpa only [Function.update_of_ne hk] using hm k
    apply sliceL1_ae
    refine integrable_of_gaussian_bound (C := 1) (x := z i) ht
      (measurable_atomicKernel W hmh (hU h hh) measurable_const measurable_const measurable_const measurable_id) ?_
    intro x
    have h' := atomicKernel_bound W hmh (hU h hh) le_rfl ht (z i) x
    simpa only [sub_zero, one_mul, heatKernel_neg, neg_sub] using
      (show 0 ≤ kernelOn (U h) 0 t (z i) x ∧ kernelOn (U h) 0 t (z i) x ≤
        1 * heatKernel t (z i-x) by rw [one_mul, ← heatKernel_neg t (z i-x), neg_sub]; simpa only [sub_zero] using h')
  obtain ⟨M, hM, hMeq, _⟩ := finitePoint_hasDerivWithinAt_mixed W hm i j ht hU hP
  have hh := (testL1 hfm hfB).hasFDerivAt.comp_hasDerivWithinAt 0 hM
  have he : testL1 hfm hfB M =
      ∫ p : ℝ × ℝ, semigroupWeight t f K D p.1 p.2 * E p.1 p.2 ∂sourceMeasure t := by
    rw [testL1_apply, ← (mixedDuhamel_fubini hfm hf hf₀ hKm hDm hEm hK
      (fun r hr y => (hD r hr y).1) (fun r hr y => (hE r hr y).1) hpair).2]
    exact integral_congr_ae (hMeq.mono fun x hx => congrArg (f x * ·) hx)
  simp only [map_neg, he] at hh
  refine hh.congr_of_mem (fun r hr => ?_) (show -(m j) ≤ 0 from neg_nonpos.mpr (hm j))
  simp only [Function.comp_apply, testL1_apply]
  exact integral_congr_ae ((hP r hr).mono fun x hx => congrArg (f x * ·) hx.symm)

omit [Fintype ι] in
private theorem update_nonneg [DecidableEq ι] {m : ι → ℝ} (hm : ∀ k, 0 ≤ m k)
    (j : ι) {a : ℝ} (ha : 0 ≤ a) (k : ι) : 0 ≤ Function.update m j a k := by
  by_cases hk : k = j
  · subst k
    simpa only [Function.update_self] using ha
  · simpa only [Function.update_of_ne hk] using hm k

private theorem finite_pair_derivatives [DecidableEq ι] (W : PhysicalBridgeDrivingLaw ν)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {i j : ι} (hij : i ≠ j)
    {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {U : ℝ → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ r ≥ 0, ∀ s ≥ 0, IsFinitePointLimit (Function.update (Function.update m i r) j s) z (U r s))
    {f : ℝ → ℝ} (hf : Integrable f) (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B) :
    let V := fun r s => ∫ x, f x * U r s (t,x)
    let Dq := fun s => ∫ x, f x * kernelOn (U a s) 0 t (z i) x
    let K := fun r x y => kernelOn (U a b) r t y x
    let D := fun r y => kernelOn (U a b) 0 r (z i) y
    let E := fun r y => kernelOn (U a b) 0 r (z j) y
    (∀ s ≥ b, HasDerivWithinAt (fun r => V r s) (Dq s) (Ici a) a) ∧
    HasDerivWithinAt (V a) (∫ x, f x * E t x) (Ici b) b ∧
    Integrable (fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2) (sourceMeasure t) ∧
    HasDerivWithinAt Dq (-(∫ p : ℝ × ℝ, semigroupWeight t f K D p.1 p.2 * E p.1 p.2 ∂sourceMeasure t))
      (Ici b) b := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hsb := hb.trans hs
    have hh (r : ℝ) (hr : 0 ≤ r) :
        IsFinitePointLimit (Function.update (Function.update m j s) i r) z (U r s) := by
      rw [← Function.update_comm hij]
      exact hU r hr s hsb
    exact (tested_atomic_strength (update_nonneg hm j hsb) i ht ha hh hfm hfB).mono
      (Ici_subset_Ici.mpr ha)
  · exact (tested_atomic_strength (update_nonneg hm i ha) j ht hb (hU a ha) hfm hfB).mono
      (Ici_subset_Ici.mpr hb)
  have hb' : Function.update (Function.update m i a) j b j = b := Function.update_self ..
  have hs (h : ℝ) (hh : -(Function.update (Function.update m i a) j b j) ≤ h) :
      IsFinitePointLimit (Function.update (Function.update (Function.update m i a) j b) j
        (Function.update (Function.update m i a) j b j+h)) z (U a (b+h)) := by
    simp only [hb', Function.update_idem] at *
    exact hU a ha (b+h) (by linarith)
  obtain ⟨hI, hDer⟩ := atomic_tested_mixed W (update_nonneg (update_nonneg hm i ha) j hb)
    i j ht hs hf hfm hf₀ hfB
  simp only [add_zero, hb'] at hDer hI
  refine ⟨hI, ?_⟩
  have hlin : HasDerivWithinAt (fun s : ℝ => s-b) 1 (Ici b) b :=
    (hasDerivWithinAt_id b (Ici b)).sub_const b
  have hmaps : MapsTo (fun s : ℝ => s-b) (Ici b) (Ici (-b)) :=
    fun s hs => show -b ≤ s-b by linarith [show b ≤ s from hs]
  have hc := hDer.comp_of_eq b hlin hmaps (show (0 : ℝ) = b-b by simp)
  simpa only [Function.comp_def, show ∀ s : ℝ, b + (s-b) = s by intro s; ring,
    mul_one] using hc

set_option maxHeartbeats 600000 in
/-- The two-strength Laplace law gives the screened mixed moment with
its actual killed-kernel Duhamel term. The finite positive profile and
all three tested derivatives are supplied by the atomic construction. -/
theorem atomic_mixed_laplace_identity [DecidableEq ι] (W : PhysicalBridgeDrivingLaw ν)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : 0 ≤ᵐ[μ] X) (hY₀ : 0 ≤ᵐ[μ] Y)
    (hXi : Integrable X μ) (hXY : Integrable (fun w => X w * Y w) μ)
    {m z : ι → ℝ} (hm : ∀ k, 0 ≤ m k) {i j : ι} (hij : i ≠ j)
    {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {U : ℝ → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ r ≥ 0, ∀ s ≥ 0, IsFinitePointLimit (Function.update (Function.update m i r) j s) z (U r s))
    {f : ℝ → ℝ} (hf : Integrable f) (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B)
    (hLap : ∀ r ≥ a, ∀ s ≥ b, (∫ w, Real.exp (-(r*X w+s*Y w)) ∂μ) =
      Real.exp (-(∫ x, f x * U r s (t,x)))) :
    let K := fun r x y => kernelOn (U a b) r t y x
    let D := fun r y => kernelOn (U a b) 0 r (z i) y
    let E := fun r y => kernelOn (U a b) 0 r (z j) y
    Integrable (fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2) (sourceMeasure t) ∧
    (∫ w, X w * Y w * Real.exp (-(a*X w+b*Y w)) ∂μ) =
      Real.exp (-(∫ x, f x * U a b (t,x))) *
      ((∫ x, f x * D t x) * (∫ x, f x * E t x) +
        ∫ p : ℝ × ℝ, semigroupWeight t f K D p.1 p.2 * E p.1 p.2 ∂sourceMeasure t) := by
  dsimp only
  obtain ⟨hD, hE, hI, hDer⟩ := finite_pair_derivatives (m := m) (z := z) (a := a) (b := b) (U := U)
    W hm hij ht ha hb hU hf hfm hf₀ hfB
  refine ⟨hI, ?_⟩
  exact mixed_laplace_moment (U := fun r s => ∫ x, f x * U r s (t,x))
    hX hY hX₀ hY₀ hXi hXY ha hb hLap hD hE hDer


private theorem zero_other_atoms_pointSource [DecidableEq ι] {m z : ι → ℝ} {i : ι}
    {U : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U)
    (hm : ∀ k ≠ i, m k = 0) :
    IsPointSourceLimit (m i) (z i) U := by
  have hfree (r x : ℝ) : finiteHeat m z r x = m i * heatKernel r (x-z i) := by
    unfold finiteHeat
    exact Finset.sum_eq_single i (fun j _ hji => by rw [hm j hji, zero_mul])
      (fun hi => (hi (Finset.mem_univ i)).elim)
  refine ⟨hU.1, fun r hr x => ⟨(hU.2.1 r hr x).1, (hU.2.1 r hr x).2.1.trans_eq (hfree r x)⟩, ?_⟩
  intro r hr e he
  obtain ⟨η, hη, h⟩ := hU.2.2 r hr e he
  refine ⟨η, hη, ?_⟩
  intro ε v hε hlt hv
  refine h hε hlt ⟨hv.1, ?_⟩
  intro s hs x
  rw [show finiteHeat m z ε = (fun x => m i * heatKernel ε (x-z i)) from funext (hfree ε), hfree]
  exact hv.2 s hs x

private theorem point_kernel_comp {q c : ℝ} (hq : 0 ≤ q)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V) {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (x : ℝ) :
    kernelOn V 0 t c x = ∫ y, kernelOn V r t y x * kernelOn V 0 r c y := by
  let Us := heatCoordinateShift 0 c V
  have hUs : IsPointSourceLimit q 0 Us := by simpa only [sub_self] using hV.spatial_shift c
  have hs (a s y w : ℝ) :
      finitePointSourceKilledHeatKernel Us a s y w = finitePointSourceKilledHeatKernel V a s (y+c) (w+c) := by
    simpa only [Us, add_zero] using finitePointSourceKilledHeatKernel_coordinate_shift V 0 c a s y w
  have h := finitePointSourceKilledHeatKernel_comp hq le_rfl hr hrt hUs 0 (x-c)
  simp only [hs, zero_add, sub_add_cancel] at h
  rw [kernelOn_eq le_rfl (hr.trans hrt)]
  simp only [kernelOn_eq le_rfl hr, kernelOn_eq hr.le hrt]
  rw [h]
  exact integral_add_right_eq_self (fun y => finitePointSourceKilledHeatKernel V r t y x *
    finitePointSourceKilledHeatKernel V 0 r c y) c

/-- Centered and off-diagonal bounds from one physical spectral exponent. -/
structure PhysicalSingleProposalEnvelope (ell C : ℝ) : Prop where
  centered : ∀ {q c s : ℝ}, 0 < q → 0 < s → ∀ {V}, IsPointSourceLimit q c V → ∀ x,
    kernelOn V 0 s c x ≤ C * s ^ (-(1/2 : ℝ)) *
      min 1 ((q^2*s)^(-ell)) * Real.exp (-((1/3) * (x-c)^2/s))
  offDiagonal : ∀ {q c s : ℝ}, 0 < q → 0 < s → ∀ {V}, IsPointSourceLimit q c V → ∀ y x,
    kernelOn V 0 s y x ≤ C * SelectionMixedUpper.offDiagonalEnvelope ell ((q⁻¹)^2+(y-c)^2) s

/-- The published physical estimates supply a uniform pair of envelopes.
The same selected exponent applies to every center, strength, and lag. -/
theorem exists_physicalSingleProposalEnvelope (W : PhysicalBridgeDrivingLaw ν)
    {d : ℝ} (hd : 1/4 < d) (hd' : d < 1/2) :
    ∃ ell ∈ Ioo (1/2 : ℝ) 1, ∃ C > (0 : ℝ), PhysicalSingleProposalEnvelope ell C := by
  obtain ⟨B, _, F, hF, hFB, ell, hell, _, C, hC, h⟩ :=
    exists_physicalProposalKernel_upper_of_drivingLaw W hd hd'
  have hget {q c : ℝ} (hq : 0 < q) {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V) :=
    h (τ := 0) (M := q * kernelConstant) (v := V) (U := V) hq hV hV.1 (by
      intro r hr x
      rw [zero_add]
      refine ⟨le_rfl, ((hV.2.1 r hr x).2.trans
        (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq.le)).trans_eq ?_⟩
      rw [div_eq_mul_inv, finiteHeat_kernel_zero_invSqrt hr, mul_assoc]
      rfl)
  refine ⟨ell, hell, C, hC, ⟨?_, ?_⟩⟩
  · intro q c s hq hs V hV x
    rw [kernelOn_eq le_rfl hs]
    simpa only [zero_add] using ((hget hq hV).2 hs x).2
  · intro q c s hq hs V hV y x
    rw [kernelOn_eq le_rfl hs]
    simpa only [zero_add, SelectionMixedUpper.offDiagonalEnvelope, mul_assoc] using
      ((hget hq hV).1 hs le_rfl (by linarith : (0 : ℝ) ≤ s/2) y x).2

set_option maxHeartbeats 600000 in
/-- One-point and mixed one-point upper bounds for the same physical
kernel exponent. The Laplace law uses exactly the two atomic insertions,
including a zero strength for the second field value. -/
theorem atomic_one_point_upper [DecidableEq ι] (W : PhysicalBridgeDrivingLaw ν)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : 0 ≤ᵐ[μ] X) (hY₀ : 0 ≤ᵐ[μ] Y)
    (hXi : Integrable X μ) (hXY : Integrable (fun w => X w * Y w) μ)
    {z : ι → ℝ} {i j : ι} (hij : i ≠ j)
    {t q ell C : ℝ} (ht : 1 ≤ t) (hq : 0 < q) (hell : 1 / 2 < ell) (hC : 0 ≤ C)
    {U : ℝ → ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ r ≥ 0, ∀ s ≥ 0, IsFinitePointLimit
      (Function.update (Function.update (fun _ : ι => (0 : ℝ)) i r) j s) z (U r s))
    {f : ℝ → ℝ} (hf : Integrable f) (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B)
    (hLap : ∀ r ≥ q, ∀ s ≥ 0, (∫ w, Real.exp (-(r*X w+s*Y w)) ∂μ) =
      Real.exp (-(∫ x, f x * U r s (t,x))))
    (hEnv : PhysicalSingleProposalEnvelope ell C) :
    let L := fun w => q ^ (2 * ell) * X w * Real.exp (-(q * X w))
    (∫ w, L w ∂μ) ≤ C * (∫ x, f x) ∧
    Integrable (fun w => L w * Y w) μ ∧
    (∫ w, L w * Y w ∂μ) ≤
      (C * (∫ x, f x) * C * ((∫ x, f x) + (2 + 1/(ell-1/2)))) * (q⁻¹+|z j-z i|) := by
  let m := Function.update (Function.update (fun _ : ι => (0 : ℝ)) i q) j 0
  have hm := update_nonneg (update_nonneg (m := fun _ : ι => (0 : ℝ)) (fun _ => le_rfl) i hq.le) j (show (0 : ℝ) ≤ 0 from le_rfl)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hBase : IsFinitePointLimit m z (U q 0) := hU q hq.le 0 le_rfl
  have hPoint : IsPointSourceLimit q (z i) (U q 0) := by
    have h := zero_other_atoms_pointSource (i := i) hBase (fun k hk => by
      by_cases hkj : k = j
      · simp [m,hkj]
      · simp [m, Function.update_of_ne hkj, Function.update_of_ne hk])
    simpa only [m, Function.update_of_ne hij, Function.update_self] using h
  let K := fun r x y => kernelOn (U q 0) r t y x
  let D := fun r y => kernelOn (U q 0) 0 r (z i) y
  let E := fun r y => kernelOn (U q 0) 0 r (z j) y
  have hmK : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) :=
    measurable_atomicKernel W hm hBase measurable_fst measurable_const measurable_snd.snd measurable_snd.fst
  have hmD : Measurable (fun p : ℝ × ℝ => D p.1 p.2) :=
    measurable_atomicKernel W hm hBase measurable_const measurable_fst measurable_const measurable_snd
  have hmE : Measurable (fun p : ℝ × ℝ => E p.1 p.2) :=
    measurable_atomicKernel W hm hBase measurable_const measurable_fst measurable_const measurable_snd
  have hD (r : ℝ) (hr : 0 < r) (x : ℝ) : 0 ≤ D r x ∧ D r x ≤ heatKernel r (x-z i) := by
    simpa only [D, sub_zero] using atomicKernel_bound W hm hBase le_rfl hr (z i) x
  have hE (r : ℝ) (hr : r ∈ Ioc 0 t) (x : ℝ) :
      0 ≤ E r x ∧ E r x ≤ C * SelectionMixedUpper.offDiagonalEnvelope ell ((q⁻¹)^2+(z j-z i)^2) r :=
    ⟨(atomicKernel_bound W hm hBase le_rfl hr.1 (z j) x).1, hEnv.offDiagonal hq hr.1 hPoint (z j) x⟩
  have hDtm : Measurable (D t) := hmD.comp (measurable_const.prodMk measurable_id)
  have hDt : Integrable (fun x => f x * D t x) := by
    refine (hf.const_mul (heatKernel t 0)).mono' (hfm.mul hDtm).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hf₀ x) (hD t ht₀ x).1), mul_comm (heatKernel t 0)]
      exact mul_le_mul_of_nonneg_left ((hD t ht₀ x).2.trans (heatKernel_le_at_zero ht₀ _)) (hf₀ x)
  obtain ⟨hGm, hGi, hG₀, hGprop⟩ := semigroupWeight_properties hfm hf hf₀ hmK hmD
    (fun r hr => integrable_of_gaussian_bound (C := 1) (x := z i) hr.1
      (hmD.comp (measurable_const.prodMk measurable_id)) (fun x => by
        simpa only [one_mul, heatKernel_neg, neg_sub] using
          (show 0 ≤ D r x ∧ D r x ≤ heatKernel r (z i-x) by
            rw [← heatKernel_neg r (z i-x), neg_sub]; exact hD r hr.1 x)))
    (fun r hr x => (hD r hr.1 x).1) hDt
    (fun r hr x y => atomicKernel_bound W hm hBase hr.1.le hr.2 y x)
    (fun r hr x => point_kernel_comp hq.le hPoint hr.1 hr.2 x)
  obtain ⟨hFirst, hSecond, _, hMixed⟩ := finite_pair_derivatives
    (m := fun _ : ι => (0 : ℝ)) (z := z) (U := U) (a := q) (b := 0)
    W (fun _ => le_rfl) hij ht₀ hq.le le_rfl hU hf hfm hf₀ hfB
  have hLog₀ : 0 ≤ ∫ x, f x * U q 0 (t,x) :=
    integral_nonneg fun x => mul_nonneg (hf₀ x) (hBase.2.1 t ht₀ x).1
  have hDb (x : ℝ) := And.intro (hD t ht₀ x).1 (hEnv.centered hq ht₀ hPoint x)
  have hUpper := SelectionMixedUpper.same_time_mixed_upper
    (V := fun r s => ∫ x, f x * U r s (t,x))
    (Dq := fun s => ∫ x, f x * kernelOn (U q s) 0 t (z i) x)
    (D := D t) (E := E) (G := semigroupWeight t f K D) (x := z i) (z := z j)
    hX hY hX₀ hY₀ hXi hXY
    hq hell ht hC hC (show 0 ≤ (1/3 : ℝ) by norm_num) hf hf₀ hLog₀ hLap hFirst
    hDtm hDb hmE hE rfl hSecond hGm hGi hG₀ hGprop hMixed
  refine ⟨?_, hUpper⟩
  have hEq := one_point_laplace_moment (U := fun r s => ∫ x, f x * U r s (t,x))
    hX hY hX₀ hY₀ hXi hq.le (show (0 : ℝ) ≤ 0 from le_rfl)
    (fun r hr => hLap r hr 0 le_rfl) (hFirst 0 le_rfl)
  simp only [zero_mul, add_zero] at hEq
  have hTest := SelectionMixedUpper.centered_terminal_pair_le (x := z i) (D := D t) (c := 1/3) hq (by linarith : 0 ≤ ell)
    ht hC (show 0 ≤ (1/3 : ℝ) by norm_num) hf hf₀ hDtm hDb
  have hDnonneg : 0 ≤ ∫ x, f x * D t x :=
    integral_nonneg fun x => mul_nonneg (hf₀ x) (hD t ht₀ x).1
  calc
    _ = q ^ (2*ell) * (∫ w, X w * Real.exp (-(q*X w)) ∂μ) := by
      simp only [mul_assoc, integral_const_mul]
    _ = q ^ (2*ell) * (Real.exp (-(∫ x, f x * U q 0 (t,x))) * (∫ x, f x * D t x)) :=
      congrArg (q ^ (2*ell) * ·) hEq
    _ ≤ q ^ (2*ell) * (∫ x, f x * D t x) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hDnonneg
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hLog₀))) (Real.rpow_nonneg hq.le _)
    _ ≤ _ := hTest.2


end SBM.SelectionProposalPhysicalMoments
