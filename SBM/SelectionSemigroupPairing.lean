import SBM.SelectionMixedUpper
import SBM.HeatKernelEstimates

open MeasureTheory Set Filter

namespace SBM.SelectionSemigroupPairing

/-- Pair the terminal test with the kernel in its output variable.
The remaining variable is the source location. -/
noncomputable def adjointPair (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, f x * K x y

/-- A section dominated by a translated Gaussian is a legitimate
Lebesgue integrand, including when the Gaussian has a strength factor. -/
theorem integrable_of_gaussian_bound {u C x : ℝ} (hu : 0 < u)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hbound : ∀ y, 0 ≤ g y ∧ g y ≤ C * SBM.heatKernel u (x - y)) :
    Integrable g :=
  ((SBM.integrable_heatKernel_sub hu x).const_mul C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hbound y).1]
      exact (hbound y).2)

/-- Fixed-time Fubini for the bounded Gaussian kernel. If `g` is the
early derivative and its propagation is the terminal derivative, this
identifies the pairing needed in the same-time mixed moment. Both
iterated integrals are integrable. -/
theorem adjointPair_fubini {u : ℝ} (hu : 0 < u)
    {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    {K : ℝ → ℝ → ℝ} (hKm : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hK : ∀ x y, 0 ≤ K x y ∧ K x y ≤ SBM.heatKernel u (x - y)) :
    Integrable (fun y => adjointPair f K y * g y) ∧
      Integrable (fun x => f x * ∫ y, K x y * g y) ∧
      (∫ y, adjointPair f K y * g y) = ∫ x, f x * ∫ y, K x y * g y := by
  let A := fun p : ℝ × ℝ => f p.1 * (K p.1 p.2 * g p.2)
  let c := SBM.heatKernel u 0
  have hc : 0 ≤ c := SBM.heatKernel_nonneg _ _
  have hAi : Integrable A ((volume : Measure ℝ).prod volume) := by
    refine ((hf.norm.mul_prod hg.norm).const_mul c).mono'
      (hf.aestronglyMeasurable.comp_fst.mul (hKm.aestronglyMeasurable.mul
        hg.aestronglyMeasurable.comp_snd)) (ae_of_all _ fun p => ?_)
    change ‖f p.1 * (K p.1 p.2 * g p.2)‖ ≤ c * (‖f p.1‖ * ‖g p.2‖)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hK _ _).1,
      mul_left_comm (‖f p.1‖), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hK _ _).2.trans (SBM.heatKernel_le_at_zero hu _))
        (norm_nonneg _)) (norm_nonneg _)
  have hx (x : ℝ) : (∫ y, A (x, y)) = f x * ∫ y, K x y * g y := by
    simp only [A, integral_const_mul]
  have hy (y : ℝ) : (∫ x, A (x, y)) = adjointPair f K y * g y := by
    simp only [A, adjointPair, ← mul_assoc, integral_mul_const]
  refine ⟨by simpa only [hy] using hAi.integral_prod_right,
    by simpa only [hx] using hAi.integral_prod_left, ?_⟩
  calc
    _ = ∫ p, A p ∂(volume : Measure ℝ).prod volume := by rw [integral_prod_symm A hAi]; simp_rw [hy]
    _ = _ := by rw [integral_prod A hAi]; simp_rw [hx]


/-- The spatial density of the adjoint-tested centered derivative.
The terminal section uses the identity propagator. -/
noncomputable def semigroupWeight (t : ℝ) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (r y : ℝ) : ℝ :=
  if r = t then f y * D t y else adjointPair f (K r) y * D r y

private theorem measurable_adjointPair {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (hf : Measurable f)
    (hK : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ => adjointPair f (K p.1) p.2) := by
  let swapAxes : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) :=
    fun p => (p.1.1, (p.2, p.1.2))
  have hswap : Measurable swapAxes :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ => f p.2 * K p.1.1 p.2 p.1.2) :=
    (hf.comp measurable_snd).mul (hK.comp hswap)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Supply the measurable, nonnegative and (L^1) propagated weight
from the physical off-terminal kernel and the pointwise propagation
identity (D_t=K_{r,t}D_r). -/
theorem semigroupWeight_properties {t : ℝ} {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x)
    {K : ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hDi : ∀ r ∈ Ioo 0 t, Integrable (D r))
    (hD₀ : ∀ r ∈ Ioc 0 t, ∀ y, 0 ≤ D r y)
    (hDt : Integrable (fun x => f x * D t x))
    (hK : ∀ r ∈ Ioo 0 t, ∀ x y, 0 ≤ K r x y ∧ K r x y ≤ SBM.heatKernel (t - r) (x - y))
    (hprop : ∀ r ∈ Ioo 0 t, ∀ x, D t x = ∫ y, K r x y * D r y) :
    Measurable (fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2) ∧
      (∀ r ∈ Ioc 0 t, Integrable (semigroupWeight t f K D r)) ∧
      (∀ r ∈ Ioc 0 t, ∀ y, 0 ≤ semigroupWeight t f K D r y) ∧
      (∀ r ∈ Ioc 0 t, (∫ y, semigroupWeight t f K D r y) = ∫ x, f x * D t x) := by
  have hm₁ : Measurable (fun p : ℝ × ℝ => f p.2 * D t p.2) :=
    (hfm.comp measurable_snd).mul (hDm.comp (measurable_const.prodMk measurable_snd))
  have hm₂ := (measurable_adjointPair hfm hKm).mul hDm
  refine ⟨hm₁.ite (measurableSet_eq_fun measurable_fst measurable_const) hm₂, ?_⟩
  have hsection (r : ℝ) (hr : r ∈ Ioo 0 t) :
      Integrable (semigroupWeight t f K D r) ∧
      (∫ y, semigroupWeight t f K D r y) = ∫ x, f x * D t x := by
    have hKmr : Measurable (fun p : ℝ × ℝ => K r p.1 p.2) :=
      hKm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hi, _, he⟩ := adjointPair_fubini (sub_pos.mpr hr.2) hf (hDi r hr) hKmr (hK r hr)
    refine ⟨hi.congr (ae_of_all _ fun y => ?_), ?_⟩
    · simp [semigroupWeight, hr.2.ne]
    simp only [semigroupWeight, if_neg hr.2.ne]
    rw [he]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (f x * ·) (hprop r hr x).symm)
  have hsection' (r : ℝ) (hr : r ∈ Ioc 0 t) :
      Integrable (semigroupWeight t f K D r) ∧
      (∫ y, semigroupWeight t f K D r y) = ∫ x, f x * D t x := by
    rcases hr.2.lt_or_eq with hl | rfl
    · exact hsection r ⟨hr.1, hl⟩
    · exact ⟨hDt.congr (ae_of_all _ fun y => by simp [semigroupWeight]),
        by simp [semigroupWeight]⟩
  refine ⟨fun r hr => (hsection' r hr).1, ?_, fun r hr => (hsection' r hr).2⟩
  intro r hr y
  rcases hr.2.lt_or_eq with hl | rfl
  · rw [semigroupWeight, if_neg hl.ne]
    exact mul_nonneg (integral_nonneg fun x => mul_nonneg (hf₀ x) (hK r ⟨hr.1, hl⟩ x y).1)
      (hD₀ r hr y)
  · simp only [semigroupWeight]
    exact mul_nonneg (hf₀ y) (hD₀ r hr y)


/-- The nonnegative density of the negative mixed strength derivative
at the terminal location, in the pointwise Duhamel formula. -/
noncomputable def mixedDuhamel (t : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (D E : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, K p.1 x p.2 * (D p.1 p.2 * E p.1 p.2)
    ∂((volume.restrict (Ioc 0 t)).prod volume)

/-- Test the pointwise mixed Duhamel formula, interchanging the target
integral with the time-source integral. Integrability of the adjoint
pairing follows from the one-time envelope and semigroup preservation.
The distinct value of the identity propagator at (t) lies in a null
time slice. -/
theorem mixedDuhamel_fubini {t : ℝ} {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x)
    {K : ℝ → ℝ → ℝ → ℝ} {D E : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hEm : Measurable (fun p : ℝ × ℝ => E p.1 p.2))
    (hK : ∀ r ∈ Ioo 0 t, ∀ x y, 0 ≤ K r x y ∧ K r x y ≤ SBM.heatKernel (t - r) (x - y))
    (hD₀ : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ D r y)
    (hE₀ : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ E r y)
    (hpair : Integrable (fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2)
      ((volume.restrict (Ioc 0 t)).prod volume)) :
    Integrable (fun x => f x * mixedDuhamel t K D E x) ∧
      (∫ x, f x * mixedDuhamel t K D E x) =
        ∫ p : ℝ × ℝ, semigroupWeight t f K D p.1 p.2 * E p.1 p.2
          ∂((volume.restrict (Ioc 0 t)).prod volume) := by
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 t)).prod volume
  let A := fun p : (ℝ × ℝ) × ℝ => f p.2 * K p.1.1 p.2 p.1.2 * (D p.1.1 p.1.2 * E p.1.1 p.1.2)
  let B := fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2
  have hswap : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1, (p.2, p.1.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hAm : Measurable A := ((hfm.comp measurable_snd).mul (hKm.comp hswap)).mul
    ((hDm.mul hEm).comp measurable_fst)
  have htime : ∀ᵐ p : ℝ × ℝ ∂ν, p.1 ∈ Ioo 0 t := by
    have ht : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 t), r ∈ Ioo 0 t := by
      rw [← (Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t)))]
      exact ae_restrict_mem measurableSet_Ioo
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
      (ht.mono fun _ hr => ae_of_all _ fun _ => hr)
  have hnonneg (p : ℝ × ℝ) (hr : p.1 ∈ Ioo 0 t) (x : ℝ) : 0 ≤ A (p, x) :=
    mul_nonneg (mul_nonneg (hf₀ _) (hK _ hr _ _).1) (mul_nonneg (hD₀ _ hr _) (hE₀ _ hr _))
  have hsection (p : ℝ × ℝ) (hr : p.1 ∈ Ioo 0 t) :
      Integrable (fun x => A (p, x)) := by
    have hu : 0 < t - p.1 := sub_pos.mpr hr.2
    let c := SBM.heatKernel (t - p.1) 0 * (D p.1 p.2 * E p.1 p.2)
    refine (hf.mul_const c).mono'
      (hAm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hnonneg p hr x)]
    change f x * K p.1 x p.2 * (D p.1 p.2 * E p.1 p.2) ≤
      f x * (SBM.heatKernel (t - p.1) 0 * (D p.1 p.2 * E p.1 p.2))
    rw [← mul_assoc (f x) (SBM.heatKernel (t - p.1) 0)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hK _ hr _ _).2.trans (SBM.heatKernel_le_at_zero hu _)) (hf₀ _))
      (mul_nonneg (hD₀ _ hr _) (hE₀ _ hr _))
  have hinner (p : ℝ × ℝ) (hr : p.1 ∈ Ioo 0 t) : (∫ x, A (p, x)) = B p := by
    simp only [A, B, semigroupWeight, if_neg hr.2.ne, adjointPair, integral_mul_const]
    ring
  have hnorm : (fun p => ∫ x, ‖A (p, x)‖) =ᵐ[ν] B := htime.mono fun p hr =>
    (integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (hnonneg p hr x))).trans (hinner p hr)
  have hi : Integrable A (ν.prod volume) :=
    (integrable_prod_iff hAm.aestronglyMeasurable).2 ⟨htime.mono hsection, hpair.congr hnorm.symm⟩
  have hout (x : ℝ) : (∫ p, A (p, x) ∂ν) = f x * mixedDuhamel t K D E x := by
    simp only [A, ν, mixedDuhamel, mul_assoc, integral_const_mul]
  refine ⟨by simpa only [hout] using hi.integral_prod_right, ?_⟩
  calc
    _ = ∫ p, A p ∂ν.prod volume := by rw [integral_prod_symm A hi]; simp_rw [hout]
    _ = _ := by rw [integral_prod A hi]; exact integral_congr_ae (htime.mono hinner)


private theorem integrable_test_mul {f : ℝ → ℝ} (hfm : Measurable f) {B : ℝ}
    (hfB : ∀ x, ‖f x‖ ≤ B) (g : ℝ →₁[(volume : Measure ℝ)] ℝ) :
    Integrable (fun x => f x * g x) := by
  refine ((L1.integrable_coeFn g).norm.const_mul B).mono'
    (hfm.aestronglyMeasurable.mul (L1.integrable_coeFn g).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hfB x) (norm_nonneg _)

/-- Integrating a bounded measurable test against an L¹ derivative
is a continuous linear functional. -/
noncomputable def testL1 {f : ℝ → ℝ} (hfm : Measurable f) {B : ℝ}
    (hfB : ∀ x, ‖f x‖ ≤ B) : (ℝ →₁[(volume : Measure ℝ)] ℝ) →L[ℝ] ℝ := by
  let T : (ℝ →₁[(volume : Measure ℝ)] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, f x * g x
      map_add' := fun g h => by
        have he : (∫ x, f x * (g + h) x) = ∫ x, f x * g x + f x * h x :=
          integral_congr_ae ((Lp.coeFn_add g h).mono fun x hx => by
            change f x * (g + h) x = f x * g x + f x * h x
            rw [hx, Pi.add_apply, mul_add])
        rw [he, integral_add (integrable_test_mul hfm hfB g) (integrable_test_mul hfm hfB h)]
      map_smul' := fun c g => by
        have he : (∫ x, f x * (c • g) x) = ∫ x, c * (f x * g x) :=
          integral_congr_ae ((Lp.coeFn_smul c g).mono fun x hx => by
            change f x * (c • g) x = c * (f x * g x)
            rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm])
        rw [he, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  refine T.mkContinuous B fun g => ?_
  have hi := L1.integrable_coeFn g
  have hn : (∫ x, ‖g x‖) = ‖g‖ := by
    have h := Integrable.norm_toL1 (g : ℝ → ℝ) hi
    rw [Integrable.toL1_coeFn] at h
    exact (integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable).trans (by
      simpa only [edist_zero_right] using h.symm)
  change ‖∫ x, f x * g x‖ ≤ B * ‖g‖
  calc
    _ ≤ ∫ x, ‖f x * g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, B * ‖g x‖ :=
      integral_mono (integrable_test_mul hfm hfB g).norm (hi.norm.const_mul B)
        (fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hfB x) (norm_nonneg _))
    _ = _ := by rw [integral_const_mul, hn]

@[simp] theorem testL1_apply {f : ℝ → ℝ} (hfm : Measurable f) {B : ℝ}
    (hfB : ∀ x, ‖f x‖ ≤ B) (g : ℝ →₁[(volume : Measure ℝ)] ℝ) :
    testL1 hfm hfB g = ∫ x, f x * g x := rfl

/-- The right strength derivative in L¹, represented by the
negative Duhamel density, gives the scalar right derivative required
by the same-time mixed moment estimate. -/
theorem tested_mixed_strength_derivative {t B : ℝ} {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfB : ∀ x, ‖f x‖ ≤ B)
    {K : ℝ → ℝ → ℝ → ℝ} {D E : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hEm : Measurable (fun p : ℝ × ℝ => E p.1 p.2))
    (hK : ∀ r ∈ Ioo 0 t, ∀ x y, 0 ≤ K r x y ∧ K r x y ≤ SBM.heatKernel (t - r) (x - y))
    (hD₀ : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ D r y)
    (hE₀ : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ E r y)
    (hpair : Integrable (fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2)
      ((volume.restrict (Ioc 0 t)).prod volume))
    {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ} {M : ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hP : HasDerivWithinAt P (-M) (Ici 0) 0)
    (hM : (M : ℝ → ℝ) =ᵐ[volume] mixedDuhamel t K D E) :
    HasDerivWithinAt (fun s => ∫ x, f x * P s x)
      (-(∫ p : ℝ × ℝ, semigroupWeight t f K D p.1 p.2 * E p.1 p.2
        ∂((volume.restrict (Ioc 0 t)).prod volume))) (Ici 0) 0 := by
  have h := (testL1 hfm hfB).hasFDerivAt.comp_hasDerivWithinAt 0 hP
  have he : testL1 hfm hfB M =
      ∫ p : ℝ × ℝ, semigroupWeight t f K D p.1 p.2 * E p.1 p.2
        ∂((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [testL1_apply, ← (mixedDuhamel_fubini hfm hf hf₀ hKm hDm hEm hK hD₀ hE₀ hpair).2]
    exact integral_congr_ae (hM.mono fun x hx => congrArg (f x * ·) hx)
  simpa only [Function.comp_apply, map_neg, he, testL1_apply] using h


open SBM.SelectionMixedUpper

/-- The positive-lag Gaussian kernel, derivative envelopes, propagation
identity and exact L¹ Duhamel derivative supply the four properties
of the propagated weight and the tested strength derivative used by
the same-time mixed bound. The product integrability is derived from
the derivative envelopes. -/
theorem mixed_strength_kernel_inputs {t ell a B C x₀ : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hell : 1 / 2 < ell) (ha : 0 < a) (hC : 0 ≤ C)
    (hfm : Measurable f) (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfB : ∀ x, ‖f x‖ ≤ B)
    {K : ℝ → ℝ → ℝ → ℝ} {D E : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hEm : Measurable (fun p : ℝ × ℝ => E p.1 p.2))
    (hK : ∀ r ∈ Ioo 0 t, ∀ x y, 0 ≤ K r x y ∧ K r x y ≤ SBM.heatKernel (t - r) (x - y))
    (hD : ∀ r ∈ Ioc 0 t, ∃ u > 0, ∃ A,
      ∀ y, 0 ≤ D r y ∧ D r y ≤ A * SBM.heatKernel u (x₀ - y))
    (hE : ∀ r ∈ Ioc 0 t, ∀ y, 0 ≤ E r y ∧ E r y ≤ C * offDiagonalEnvelope ell a r)
    (hprop : ∀ r ∈ Ioo 0 t, ∀ x, D t x = ∫ y, K r x y * D r y)
    {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ} {M : ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hP : HasDerivWithinAt P (-M) (Ici 0) 0)
    (hM : (M : ℝ → ℝ) =ᵐ[volume] mixedDuhamel t K D E) :
    Measurable (fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2) ∧
      (∀ r ∈ Ioc 0 t, Integrable (semigroupWeight t f K D r)) ∧
      (∀ r ∈ Ioc 0 t, ∀ y, 0 ≤ semigroupWeight t f K D r y) ∧
      (∀ r ∈ Ioc 0 t, (∫ y, semigroupWeight t f K D r y) = ∫ x, f x * D t x) ∧
      HasDerivWithinAt (fun s => ∫ x, f x * P s x)
        (-(∫ p : ℝ × ℝ, semigroupWeight t f K D p.1 p.2 * E p.1 p.2
          ∂((volume.restrict (Ioc 0 t)).prod volume))) (Ici 0) 0 := by
  have hDsection (r : ℝ) : Measurable (D r) :=
    hDm.comp (measurable_const.prodMk measurable_id)
  have hDi (r : ℝ) (hr : r ∈ Ioc 0 t) : Integrable (D r) := by
    obtain ⟨u, hu, A, hA⟩ := hD r hr
    exact integrable_of_gaussian_bound hu (hDsection r) hA
  have hD₀ (r : ℝ) (hr : r ∈ Ioc 0 t) (y : ℝ) : 0 ≤ D r y := by
    obtain ⟨u, hu, A, hA⟩ := hD r hr
    exact (hA y).1
  have hDt : Integrable (fun x => f x * D t x) := by
    refine ((hDi t ⟨ht, le_rfl⟩).norm.const_mul B).mono'
      (hfm.aestronglyMeasurable.mul (hDsection t).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hfB x) (norm_nonneg _)
  obtain ⟨hGm, hGi, hG₀, hGprop⟩ := semigroupWeight_properties hfm hf hf₀ hKm hDm
    (fun r hr => hDi r ⟨hr.1, hr.2.le⟩) hD₀ hDt hK hprop
  have hd : 0 ≤ ∫ x, f x * D t x :=
    integral_nonneg fun x => mul_nonneg (hf₀ x) (hD₀ t ⟨ht, le_rfl⟩ x)
  have hpair := (mixed_duhamel_integral_le hell ha (Q := 1) zero_le_one hd hC hGm hEm hGi hG₀
    hE hGprop (by rw [one_mul])).1
  exact ⟨hGm, hGi, hG₀, hGprop,
    tested_mixed_strength_derivative hfm hf hf₀ hfB hKm hDm hEm hK
      (fun r hr => hD₀ r ⟨hr.1, hr.2.le⟩) (fun r hr y => (hE r ⟨hr.1, hr.2.le⟩ y).1)
      hpair hP hM⟩


/-- For every terminal location, the time-then-space form of the
archived pointwise derivative equals its product integral. The
convolution of the two Gaussian envelopes keeps variance at least
`t * min 1 σ`, even near the two endpoints of the time interval. -/
theorem mixedDuhamel_eq_iterated {t ell a σ A C x₀ : ℝ}
    (ht : 0 < t) (hσ : 0 < σ) (hell : 1 / 2 < ell) (ha : 0 < a)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    {K : ℝ → ℝ → ℝ → ℝ} {D E : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hEm : Measurable (fun p : ℝ × ℝ => E p.1 p.2))
    (hK : ∀ r ∈ Ioo 0 t, ∀ x y, 0 ≤ K r x y ∧ K r x y ≤ SBM.heatKernel (t - r) (x - y))
    (hD : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ D r y ∧ D r y ≤ A * SBM.heatKernel (σ * r) (x₀ - y))
    (hE : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ E r y ∧ E r y ≤ C * offDiagonalEnvelope ell a r)
    (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => K p.1 x p.2 * (D p.1 p.2 * E p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod volume) ∧
      mixedDuhamel t K D E x = ∫ r in Ioc 0 t, ∫ y, K r x y * (D r y * E r y) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  let F := fun p : ℝ × ℝ => K p.1 x p.2 * (D p.1 p.2 * E p.1 p.2)
  let v := min 1 σ * t
  have hv : 0 < v := mul_pos (lt_min zero_lt_one hσ) ht
  have hj : Measurable (fun p : ℝ × ℝ => (p.1, (x, p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hFm : Measurable F := (hKm.comp hj).mul (hDm.mul hEm)
  have htime : ∀ᵐ r ∂ν, r ∈ Ioo 0 t := by
    rw [show ν = volume.restrict (Ioc 0 t) from rfl, ← Measure.restrict_congr_set (μ := volume)
      (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t))]
    exact ae_restrict_mem measurableSet_Ioo
  let c := A * C * SBM.heatKernel v 0
  obtain ⟨hiEnv, _⟩ := integral_offDiagonalEnvelope (t := t) hell ha
  have hsection (r : ℝ) (hr : r ∈ Ioo 0 t) :
      Integrable (fun y => F (r, y)) ∧ (∫ y, ‖F (r, y)‖) ≤ c * offDiagonalEnvelope ell a r := by
    have hs : 0 < t - r := sub_pos.mpr hr.2
    have hu : 0 < σ * r := mul_pos hσ hr.1
    let W := fun y => SBM.heatKernel (t - r) (x - y) * SBM.heatKernel (σ * r) (y - x₀)
    let b := A * C * offDiagonalEnvelope ell a r
    have hb : 0 ≤ b := mul_nonneg (mul_nonneg hA hC) (offDiagonalEnvelope_nonneg ha.le hr.1.le)
    have hw := (SBM.integrable_heatKernel_mul_heatKernel hs hu x x₀).const_mul b
    have hpos (y : ℝ) : 0 ≤ F (r, y) :=
      mul_nonneg (hK _ hr _ _).1 (mul_nonneg (hD _ hr _).1 (hE _ hr _).1)
    have hpoint (y : ℝ) : ‖F (r, y)‖ ≤ b * W y := by
      rw [Real.norm_of_nonneg (hpos y)]
      have hd := (hD r hr y).2
      rw [show x₀ - y = -(y - x₀) by ring, SBM.heatKernel_neg] at hd
      calc
        _ ≤ SBM.heatKernel (t - r) (x - y) *
            ((A * SBM.heatKernel (σ * r) (y - x₀)) * (C * offDiagonalEnvelope ell a r)) :=
          mul_le_mul (hK r hr x y).2
            (mul_le_mul hd (hE r hr y).2 (hE r hr y).1 (mul_nonneg hA (SBM.heatKernel_nonneg _ _)))
            (mul_nonneg (hD r hr y).1 (hE r hr y).1) (SBM.heatKernel_nonneg _ _)
        _ = _ := by dsimp [b, W]; ring
    have hFi : Integrable (fun y => F (r, y)) :=
      hw.mono' (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ hpoint)
    have huv : v ≤ t - r + σ * r := by
      change min 1 σ * t ≤ t - r + σ * r
      calc
        _ = min 1 σ * (t - r) + min 1 σ * r := by ring
        _ ≤ _ := by
          have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) σ) hs.le
          have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) σ) hr.1.le
          simpa only [one_mul] using add_le_add h₁ h₂
    have hz : SBM.heatKernel (t - r + σ * r) 0 ≤ SBM.heatKernel v 0 := by
      rw [SBM.heatKernel, if_pos (add_pos hs hu), SBM.heatKernel, if_pos hv]
      simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left huv (by positivity)))
    refine ⟨hFi, (integral_mono hFi.norm hw hpoint).trans ?_⟩
    rw [integral_const_mul, show (∫ y, W y) = _ from SBM.integral_heatKernel_mul_heatKernel hs hu x x₀]
    calc
      _ ≤ b * SBM.heatKernel v 0 := mul_le_mul_of_nonneg_left
        ((SBM.heatKernel_le_at_zero (add_pos hs hu) _).trans hz) hb
      _ = _ := by dsimp [b, c]; ring
  have hi : Integrable F (ν.prod volume) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨htime.mono fun r hr => (hsection r hr).1, ?_⟩
    refine (hiEnv.const_mul c).mono' hFm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    exact htime.mono fun r hr => by
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg (F (r, y)))]
      exact (hsection r hr).2
  exact ⟨hi, integral_prod F hi⟩

end SBM.SelectionSemigroupPairing
