import SBM.SelectionScreenedHeat
import SBM.SelectionSourceMacrobox
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

namespace SBM.SelectionScreenedVariance

open SBM SBM.SelectionScreenedHeat SBM.SelectionSourceMacrobox

/-- The bounded factor in the Gaussian isometry estimate. -/
noncomputable def kernelConstant : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

theorem heatKernel_zero_eq_power {t : ℝ} (ht : 0 < t) :
    heatKernel t 0 = kernelConstant * t ^ (-(1 / 2 : ℝ)) := by
  rw [heatKernel, if_pos ht, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    mul_inv_rev, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  simp [kernelConstant, mul_comm]

theorem heatKernel_sq_le {t : ℝ} (ht : 0 < t) (z : ℝ) :
    heatKernel t z ^ 2 ≤ heatKernel t 0 * heatKernel t z := by
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero ht z) (heatKernel_nonneg _ _)

/-- The squared kernel is a Gaussian at half the lag times its total
mass, which is the centered kernel at twice the lag. -/
theorem heatKernel_sq_eq_half {t : ℝ} (ht : 0 < t) (z : ℝ) :
    heatKernel t z ^ 2 = heatKernel (2 * t) 0 * heatKernel (t / 2) z := by
  have ht₂ : 0 < 2 * t := by positivity
  have ht' : 0 < t / 2 := by positivity
  have hp : 0 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdouble : Real.sqrt (2 * Real.pi * (2 * t)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi * t) := by
    rw [show 2 * Real.pi * (2 * t) = 2 * (2 * Real.pi * t) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hhalf : Real.sqrt (2 * Real.pi * (t / 2)) = Real.sqrt (2 * Real.pi * t) / Real.sqrt 2 := by
    rw [show 2 * Real.pi * (t / 2) = (2 * Real.pi * t) / 2 by ring, Real.sqrt_div (by positivity)]
  have he : -(z ^ 2) / (2 * t) + -(z ^ 2) / (2 * t) = -(z ^ 2) / (2 * (t / 2)) := by
    field_simp [ht.ne']
    ring
  simp only [heatKernel, if_pos ht, if_pos ht₂, if_pos ht', zero_pow (by decide : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one, hdouble, hhalf]
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, he]
  field_simp [hp.ne', hs.ne']

/-- Exact Gaussian convolution with the squared noise kernel. -/
theorem integral_sq_heatKernel_mul_heatKernel {t l : ℝ} (ht : 0 < t) (hl : 0 < l)
    (y z : ℝ) :
    (∫ x, heatKernel t (y - x) ^ 2 * heatKernel l (x - z)) =
      heatKernel (2 * t) 0 * heatKernel (t / 2 + l) (y - z) := by
  simp_rw [heatKernel_sq_eq_half ht, mul_assoc, integral_const_mul]
  rw [integral_heatKernel_mul_heatKernel (by positivity : 0 < t / 2) hl]

theorem heatFlow_nonneg_of_nonneg {u : ℝ → ℝ} (hu₀ : ∀ z, 0 ≤ u z) (t x : ℝ) :
    0 ≤ heatFlow u t x := by
  by_cases ht : 0 < t
  · rw [heatFlow, if_pos ht]
    exact integral_nonneg fun z => mul_nonneg (heatKernel_nonneg _ _) (hu₀ z)
  · simpa only [heatFlow, if_neg ht] using hu₀ x

theorem heatFlow_le_of_nonneg_of_le {u : ℝ → ℝ} {M : ℝ} (hu : Measurable u)
    (hu₀ : ∀ z, 0 ≤ u z) (huM : ∀ z, u z ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatFlow u t x ≤ M := by
  have hker := integrable_heatKernel_sub ht x
  have hk : Measurable (fun z => heatKernel t (x - z)) :=
    (continuous_heatKernel ht).measurable.comp (measurable_const.sub measurable_id)
  have hbound (z : ℝ) : heatKernel t (x - z) * u z ≤ M * heatKernel t (x - z) := by
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (huM z) (heatKernel_nonneg _ _)
  have hi : Integrable (fun z => heatKernel t (x - z) * u z) :=
    (hker.const_mul M).mono' (hk.mul hu).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (hu₀ z))]
      exact hbound z)
  rw [heatFlow, if_pos ht]
  have h := integral_mono hi (hker.const_mul M) hbound
  simpa only [integral_const_mul, integral_heatKernel_sub ht, mul_one] using h

theorem measurable_heatKernel_pair : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
  unfold heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

theorem measurable_heatFlow_space {u : ℝ → ℝ} (hu : Measurable u) (l : ℝ) :
    Measurable (heatFlow u l) := by
  by_cases hl : 0 < l
  · have hk : Measurable (fun p : ℝ × ℝ => heatKernel l (p.1 - p.2)) :=
      (continuous_heatKernel hl).measurable.comp (measurable_fst.sub measurable_snd)
    have h := ((hk.mul (hu.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
    rw [show heatFlow u l = (fun x => ∫ z, heatKernel l (x - z) * u z) from
      funext fun x => by rw [heatFlow, if_pos hl]]
    exact h
  · rw [show heatFlow u l = u from funext fun x => by rw [heatFlow, if_neg hl]]
    exact hu

/-- The archive's spatial variance envelope. The final heat flow uses
the full elapsed lag. The proof supplies both the integrability of the
actual spatial contribution and its semigroup upper bound. -/
theorem spatial_variance_le {u a : ℝ → ℝ} {M t l : ℝ}
    (hu : Measurable u) (hu₀ : ∀ z, 0 ≤ u z) (huM : ∀ z, u z ≤ M)
    (ha : Measurable a) (ha₀ : ∀ z, 0 ≤ a z) (ha_le : ∀ z, a z ≤ heatFlow u l z)
    (ht : 0 < t) (hl : 0 < l) (y : ℝ) :
    Integrable (fun z => heatKernel t (y - z) ^ 2 * a z) ∧
      (∫ z, heatKernel t (y - z) ^ 2 * a z) ≤ heatKernel t 0 * heatFlow u (t + l) y := by
  have hk : Measurable (fun z => heatKernel t (y - z)) :=
    (continuous_heatKernel ht).measurable.comp (measurable_const.sub measurable_id)
  have hEnv : Integrable (fun z => heatKernel t (y - z) * heatFlow u l z) := by
    refine ((integrable_heatKernel_sub ht y).const_mul M).mono'
      (hk.mul (measurable_heatFlow_space hu l)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatFlow_nonneg_of_nonneg hu₀ l z)),
      mul_comm M]
    exact mul_le_mul_of_nonneg_left (heatFlow_le_of_nonneg_of_le hu hu₀ huM hl z) (heatKernel_nonneg _ _)
  have hpoint (z : ℝ) :
      heatKernel t (y - z) ^ 2 * a z ≤ heatKernel t 0 * (heatKernel t (y - z) * heatFlow u l z) := by
    calc
      _ ≤ (heatKernel t 0 * heatKernel t (y - z)) * a z :=
        mul_le_mul_of_nonneg_right (heatKernel_sq_le ht _) (ha₀ z)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (ha_le z)
          (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
  have hi : Integrable (fun z => heatKernel t (y - z) ^ 2 * a z) :=
    (hEnv.const_mul (heatKernel t 0)).mono' ((hk.pow_const _).mul ha).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ha₀ z))]
        exact hpoint z)
  refine ⟨hi, (integral_mono hi (hEnv.const_mul (heatKernel t 0)) hpoint).trans_eq ?_⟩
  rw [integral_const_mul, ← heatFlow_semigroup hu (fun z => by rw [abs_of_nonneg (hu₀ z)]; exact huM z)
    ht.le hl.le, heatFlow, if_pos ht]

/-- The singularity at the terminal lag is integrable with an exact
Gaussian factor. The open terminal interval agrees with the archived
isometry domain. -/
theorem terminal_kernel_integral {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun l => heatKernel (r - l) 0) (Ioo 0 r) ∧
      (∫ l in Ioo 0 r, heatKernel (r - l) 0) = 2 * kernelConstant * Real.sqrt r := by
  have hI : IntervalIntegrable (fun l : ℝ => (r - l) ^ (-(1 / 2 : ℝ))) volume 0 r := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
      (by norm_num : -1 < -(1 / 2 : ℝ))).comp_sub_left r
    simpa only [sub_zero, sub_self] using h.symm
  have hi : IntegrableOn (fun l : ℝ => kernelConstant * (r - l) ^ (-(1 / 2 : ℝ))) (Ioo 0 r) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mp hI).const_mul _
  have heq : (fun l => heatKernel (r - l) 0) =ᵐ[volume.restrict (Ioo 0 r)]
      fun l => kernelConstant * (r - l) ^ (-(1 / 2 : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hl => heatKernel_zero_eq_power (sub_pos.mpr hl.2)
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-(1 / 2 : ℝ))),
    sub_self, sub_zero, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
    sub_zero, ← Real.sqrt_eq_rpow]
  ring

/-- The full variance integral on the archived open time interval.
The semigroup supplies a fixed terminal mean at every intermediate
time and removes the apparent initial-time singularity. -/
theorem variance_integral_le {u : ℝ → ℝ} {a : ℝ × ℝ → ℝ} {M r : ℝ}
    (hu : Measurable u) (hu₀ : ∀ z, 0 ≤ u z) (huM : ∀ z, u z ≤ M)
    (ha : Measurable a) (ha₀ : ∀ p, 0 ≤ a p)
    (ha_le : ∀ l ∈ Ioo 0 r, ∀ z, a (l, z) ≤ heatFlow u l z)
    (hr : 0 < r) (y : ℝ) :
    let rate := fun l => ∫ z, heatKernel (r - l) (y - z) ^ 2 * a (l, z)
    IntegrableOn rate (Ioo 0 r) ∧
      (∫ l in Ioo 0 r, rate l) ≤ 2 * kernelConstant * Real.sqrt r * heatFlow u r y := by
  let rate := fun l => ∫ z, heatKernel (r - l) (y - z) ^ 2 * a (l, z)
  have hk : Measurable (fun p : ℝ × ℝ => heatKernel (r - p.1) (y - p.2)) :=
    measurable_heatKernel_pair.comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
  have hm : StronglyMeasurable rate := ((hk.pow_const _).mul ha).stronglyMeasurable.integral_prod_right'
  have hpoint (l : ℝ) (hl : l ∈ Ioo 0 r) :
      rate l ≤ heatKernel (r - l) 0 * heatFlow u r y := by
    have hal : Measurable (fun z => a (l, z)) := ha.comp (measurable_const.prodMk measurable_id)
    simpa only [sub_add_cancel] using
      (spatial_variance_le hu hu₀ huM hal (fun z => ha₀ (l, z)) (ha_le l hl)
        (sub_pos.mpr hl.2) hl.1 y).2
  have hEnv := (terminal_kernel_integral hr).1.mul_const (heatFlow u r y)
  have he : ∀ᵐ l ∂volume.restrict (Ioo 0 r),
      rate l ≤ heatKernel (r - l) 0 * heatFlow u r y :=
    (ae_restrict_mem measurableSet_Ioo).mono hpoint
  have hi : IntegrableOn rate (Ioo 0 r) :=
    hEnv.mono' hm.aestronglyMeasurable (he.mono fun l hl => by
      rw [Real.norm_of_nonneg (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (ha₀ (l, z)))]
      exact hl)
  refine ⟨hi, (integral_mono_ae hi hEnv he).trans_eq ?_⟩
  rw [integral_mul_const, (terminal_kernel_integral hr).2]

/-- The coefficient in the screened upper mean envelope. -/
noncomputable def screenedMeanConstant (b C : ℝ) : ℝ := kernelConstant * Real.exp (8 * b) * C

/-- The same deterministic constant applies uniformly on the
positive-age occupation window and for all regularizations. -/
noncomputable def screenedSecondMomentConstant (b C : ℝ) : ℝ :=
  2 * screenedMeanConstant b C ^ 2 + 2 * kernelConstant * screenedMeanConstant b C

theorem screenedSecondMomentConstant_pos {b C : ℝ} (hC : 0 < C) :
    0 < screenedSecondMomentConstant b C := by
  unfold screenedSecondMomentConstant screenedMeanConstant kernelConstant
  positivity

/-- The Gaussian screen controls both terms of the local second moment.
In the isometry term the factor from the time integration cancels the
inverse square root in the mean envelope. -/
theorem screened_heat_variance_bound {u : ℝ → ℝ} (hu : Integrable u) (hu₀ : ∀ z, 0 ≤ u z)
    {b C r y : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8)
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hscreen : (∫ z, Real.exp (-b * z ^ 2) * u z) ≤ C) :
    heatFlow u r y ^ 2 + 2 * kernelConstant * Real.sqrt r * heatFlow u r y ≤
      screenedSecondMomentConstant b C := by
  let A := screenedMeanConstant b C
  let P := heatFlow u r y
  have hr₀ : 0 < r := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr₀
  have hP₀ : 0 ≤ P := heatFlow_nonneg_of_nonneg hu₀ r y
  have hP : P ≤ A * r ^ (-(1 / 2 : ℝ)) :=
    heatFlow_screen_upper hu hu₀ hb₀ hb ⟨hr₀, hr.2⟩
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) hscreen
  rw [Real.rpow_neg hr₀.le, ← Real.sqrt_eq_rpow] at hP
  have hcancel : P * Real.sqrt r ≤ A := by
    have h := mul_le_mul_of_nonneg_right hP hs.le
    rwa [mul_assoc, inv_mul_cancel₀ hs.ne', mul_one] at h
  have hsq := pow_le_pow_left₀ (mul_nonneg hP₀ hs.le) hcancel 2
  rw [mul_pow, Real.sq_sqrt hr₀.le] at hsq
  have hhalf := mul_le_mul_of_nonneg_left hr.1 (sq_nonneg P)
  have hbase : P ^ 2 ≤ 2 * A ^ 2 := by linarith
  have hk : 0 ≤ 2 * kernelConstant := by unfold kernelConstant; positivity
  have hvar := mul_le_mul_of_nonneg_left hcancel hk
  change P ^ 2 + 2 * kernelConstant * Real.sqrt r * P ≤ 2 * A ^ 2 + 2 * kernelConstant * A
  calc
    _ = P ^ 2 + (2 * kernelConstant) * (P * Real.sqrt r) := by ring
    _ ≤ _ := add_le_add hbase hvar

/-- The screened macrobox second moment from the exact unforced mild
identity, heat-flow mean, and stochastic isometry. The input `N` is
the stochastic convolution at the observation point, already in L²
as supplied by the stochastic isometry. -/
theorem screened_point_second_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : ℝ → ℝ} (hu : Integrable u) (hum : Measurable u)
    (hu₀ : ∀ z, 0 ≤ u z) {M : ℝ} (huM : ∀ z, u z ≤ M)
    {b C ξ r y : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8) (hξ : 0 ≤ ξ)
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hscreen : (∫ z, Real.exp (-b * z ^ 2) * u z) ≤ C)
    {X : Ω × (ℝ × ℝ) → ℝ} (hX : Measurable X) (hX₀ : ∀ p, 0 ≤ X p)
    (hXi : ∀ l ∈ Ioo 0 r, ∀ z, Integrable (fun ω => X (ω, l, z)) μ)
    (hmean : ∀ l ∈ Ioc 0 r, ∀ z, (∫ ω, X (ω, l, z) ∂μ) = heatFlow u l z)
    {N : Ω → ℝ} (hN : MemLp N 2 μ)
    (hmild : (fun ω => X (ω, r, y)) =ᵐ[μ] fun ω => heatFlow u r y + N ω)
    (hIso : (∫ ω, N ω ^ 2 ∂μ) =
      ∫ l in Ioo 0 r, ∫ z, heatKernel (r - l) (y - z) ^ 2 *
        (∫ ω, regularizedCoeff ξ (X (ω, l, z)) ^ 2 ∂μ)) :
    MemLp (fun ω => X (ω, r, y)) 2 μ ∧
      (∫ ω, X (ω, r, y) ^ 2 ∂μ) ≤ screenedSecondMomentConstant b C := by
  let P := heatFlow u r y
  let a := fun p : ℝ × ℝ => ∫ ω, regularizedCoeff ξ (X (ω, p)) ^ 2 ∂μ
  have hr₀ : 0 < r := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1
  have hψ : Measurable (fun p : Ω × (ℝ × ℝ) => regularizedCoeff ξ (X p) ^ 2) := by
    unfold regularizedCoeff
    fun_prop
  have ha : Measurable a := hψ.stronglyMeasurable.integral_prod_left'.measurable
  have ha_le (l : ℝ) (hl : l ∈ Ioo 0 r) (z : ℝ) : a (l, z) ≤ heatFlow u l z := by
    let f := fun ω => regularizedCoeff ξ (X (ω, l, z)) ^ 2
    have hdom (ω : Ω) : f ω ≤ X (ω, l, z) := regularizedCoeff_sq_le hξ (hX₀ _)
    have hf : Measurable f := hψ.comp (measurable_id.prodMk measurable_const)
    have hfi : Integrable f μ := (hXi l hl z).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom ω)
    exact (integral_mono hfi (hXi l hl z) hdom).trans_eq (hmean l ⟨hl.1, hl.2.le⟩ z)
  have hvar := (variance_integral_le hum hu₀ huM ha
    (fun p => integral_nonneg fun _ => sq_nonneg _) ha_le hr₀ y).2
  have hNi := hN.integrable one_le_two
  have hn0 : (∫ ω, N ω ∂μ) = 0 := by
    have h := (hmean r ⟨hr₀, le_rfl⟩ y).symm.trans (integral_congr_ae hmild)
    rw [integral_add (integrable_const _) hNi] at h
    simpa [P] using h
  refine ⟨(memLp_congr_ae hmild).2 ((memLp_const P).add hN), ?_⟩
  have hmoment : (∫ ω, X (ω, r, y) ^ 2 ∂μ) = P ^ 2 + ∫ ω, N ω ^ 2 ∂μ := by
    calc
      _ = ∫ ω, (P ^ 2 + (2 * P) * N ω) + N ω ^ 2 ∂μ :=
        integral_congr_ae (hmild.mono fun ω hω => by
          change X (ω, r, y) = P + N ω at hω
          rw [hω]
          ring)
      _ = (∫ ω, P ^ 2 + (2 * P) * N ω ∂μ) + ∫ ω, N ω ^ 2 ∂μ :=
        integral_add ((integrable_const (P ^ 2)).add (hNi.const_mul (2 * P))) hN.integrable_sq
      _ = _ := by
        have ha : (∫ ω, P ^ 2 + (2 * P) * N ω ∂μ) =
            (∫ _ω, P ^ 2 ∂μ) + ∫ ω, (2 * P) * N ω ∂μ :=
          integral_add (integrable_const (P ^ 2)) (hNi.const_mul (2 * P))
        rw [ha, integral_const_mul, hn0]
        simp
  rw [hmoment, hIso]
  exact (add_le_add_left hvar (P ^ 2)).trans (screened_heat_variance_bound hu hu₀ hb₀ hb hr hy hscreen)

end SBM.SelectionScreenedVariance
