import SBM.HeatDuhamelSemigroup

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

private theorem integral_open_derivative {E L : ℝ → ℝ} {a s : ℝ} (has : a ≤ s)
    (hL : ContinuousOn L (Icc a s)) (hd : ∀ v ∈ Icc a s, HasDerivAt E (L v) v) :
    (∫ v in Ioo a s, L v) = E s - E a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le has]
  have hi : IntervalIntegrable L volume a s := hL.intervalIntegrable_of_Icc has
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x ?_) hi
  rwa [uIcc_of_le has] at hx

private theorem integral_primitive_mul_derivative {G E L : ℝ → ℝ}
    (hG : Measurable G) (hL : Measurable L) {a s M N : ℝ}
    (hM₀ : 0 ≤ M) (hN₀ : 0 ≤ N)
    (hboundG : ∀ v ∈ Ioo a s, |G v| ≤ M)
    (hboundL : ∀ v ∈ Ioo a s, |L v| ≤ N)
    (hc : ContinuousOn L (Icc a s)) (hd : ∀ v ∈ Icc a s, HasDerivAt E (L v) v) :
    IntegrableOn (fun v => L v * ∫ r in Ioo a v, G r) (Ioo a s) ∧
      (∫ v in Ioo a s, L v * ∫ r in Ioo a v, G r) =
        ∫ r in Ioo a s, (E s - E r) * G r := by
  let S := Ioo a s
  let ν : Measure ℝ := volume.restrict S
  let H : ℝ × ℝ → ℝ := fun p => if p.2 < p.1 then L p.1 * G p.2 else 0
  have hH : Measurable H := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((hL.comp measurable_fst).mul (hG.comp measurable_snd)) measurable_const
  have hc₁ : Integrable (fun _ : ℝ => N) ν := integrableOn_const (by simp [S, Real.volume_Ioo])
  have hc₂ : Integrable (fun _ : ℝ => M) ν := integrableOn_const (by simp [S, Real.volume_Ioo])
  have hInt : Integrable H (ν.prod ν) := by
    refine (hc₁.mul_prod hc₂).mono' hH.aestronglyMeasurable ?_
    have hv : ∀ᵐ p ∂ν.prod ν, p.1 ∈ S :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioo)
    have hr : ∀ᵐ p ∂ν.prod ν, p.2 ∈ S :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hv, hr] with p hp hq
    dsimp only [H]
    split
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hboundL _ hp) (hboundG _ hq) (abs_nonneg _) hN₀
    · simpa using mul_nonneg hN₀ hM₀
  have hvInt (v : ℝ) (hv : v ∈ S) :
      (∫ r, H (v, r) ∂ν) = L v * ∫ r in Ioo a v, G r := by
    have hset : Ioo a v ⊆ S := Ioo_subset_Ioo_right hv.2.le
    calc
      _ = ∫ r, (Ioo a v).indicator (fun r => L v * G r) r ∂ν := by
        apply integral_congr_ae
        refine (ae_restrict_mem measurableSet_Ioo).mono fun r (hr : r ∈ S) => ?_
        have hr' : r ∈ Ioo a v ↔ r < v := ⟨fun h => h.2, fun h => ⟨hr.1, h⟩⟩
        simp [H, Set.indicator, hr']
      _ = _ := by
        rw [integral_indicator measurableSet_Ioo, show ν.restrict (Ioo a v) = volume.restrict (Ioo a v) by
          exact Measure.restrict_restrict_of_subset hset, integral_const_mul]
  have hrInt (r : ℝ) (hr : r ∈ S) :
      (∫ v, H (v, r) ∂ν) = (E s - E r) * G r := by
    have hset : Ioo r s ⊆ S := Ioo_subset_Ioo_left hr.1.le
    calc
      _ = ∫ v, (Ioo r s).indicator (fun v => L v * G r) v ∂ν := by
        apply integral_congr_ae
        refine (ae_restrict_mem measurableSet_Ioo).mono fun v (hv : v ∈ S) => ?_
        have hv' : v ∈ Ioo r s ↔ r < v := ⟨fun h => h.1, fun h => ⟨h, hv.2⟩⟩
        simp [H, Set.indicator, hv']
      _ = _ := by
        rw [integral_indicator measurableSet_Ioo, show ν.restrict (Ioo r s) = volume.restrict (Ioo r s) by
          exact Measure.restrict_restrict_of_subset hset, integral_mul_const]
        change (∫ v in Ioo r s, L v) * G r = _
        rw [integral_open_derivative hr.2.le (hc.mono (Icc_subset_Icc_left hr.1.le))
          (fun x hx => hd x ⟨hr.1.le.trans hx.1, hx.2⟩)]
  refine ⟨hInt.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioo).mono hvInt), ?_⟩
  calc
    _ = ∫ v, (∫ r, H (v, r) ∂ν) ∂ν :=
      (setIntegral_congr_fun measurableSet_Ioo hvInt).symm
    _ = ∫ r, (∫ v, H (v, r) ∂ν) ∂ν := integral_integral_swap hInt
    _ = _ := setIntegral_congr_fun measurableSet_Ioo hrInt

private theorem primitive_integratingFactor {G E L : ℝ → ℝ}
    (hG : Measurable G) (hE : Measurable E) (hL : Measurable L)
    {a s M N P A : ℝ} (has : a ≤ s) (hM₀ : 0 ≤ M) (hN₀ : 0 ≤ N) (hP₀ : 0 ≤ P)
    (hbG : ∀ v ∈ Ioo a s, |G v| ≤ M) (hbL : ∀ v ∈ Ioo a s, |L v| ≤ N)
    (hbE : ∀ v ∈ Ioo a s, |E v| ≤ P)
    (hc : ContinuousOn L (Icc a s)) (hd : ∀ v ∈ Icc a s, HasDerivAt E (L v) v) :
    E s * (A + ∫ v in Ioo a s, G v) =
      E a * A + ∫ v in Ioo a s, (L v * (A + ∫ r in Ioo a v, G r) + E v * G v) := by
  let ν : Measure ℝ := volume.restrict (Ioo a s)
  have hGi : Integrable G ν :=
    (integrableOn_const (C := M) (by simp [Real.volume_Ioo])).mono' hG.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by simpa only [Real.norm_eq_abs] using hbG x hx)
  have hLi : Integrable L ν :=
    (integrableOn_const (C := N) (by simp [Real.volume_Ioo])).mono' hL.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by simpa only [Real.norm_eq_abs] using hbL x hx)
  have hEG : Integrable (fun v => E v * G v) ν :=
    (integrableOn_const (C := P * M) (by simp [Real.volume_Ioo])).mono'
      (hE.mul hG).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hbE x hx) (hbG x hx) (abs_nonneg _) hP₀)
  obtain ⟨hUi, hU⟩ := integral_primitive_mul_derivative hG hL hM₀ hN₀ hbG hbL hc hd
  have hsort : (∫ v, (L v * (A + ∫ r in Ioo a v, G r) + E v * G v) ∂ν) =
      (∫ v, L v * A ∂ν) + (∫ v, L v * (∫ r in Ioo a v, G r) ∂ν) + (∫ v, E v * G v ∂ν) := by
    simp_rw [mul_add]
    have hi : Integrable (fun v => L v * A + L v * ∫ r in Ioo a v, G r) ν :=
      (hLi.mul_const A).add hUi
    rw [integral_add hi hEG, integral_add (hLi.mul_const A) hUi]
  change E s * (A + ∫ v, G v ∂ν) = E a * A +
    ∫ v, (L v * (A + ∫ r in Ioo a v, G r) + E v * G v) ∂ν
  change (∫ v, L v * (∫ r in Ioo a v, G r) ∂ν) = ∫ r, (E s - E r) * G r ∂ν at hU
  have hLmass : (∫ v, L v ∂ν) = E s - E a := integral_open_derivative has hc hd
  rw [hsort, hU, integral_mul_const, hLmass]
  have hs : (∫ r, (E s - E r) * G r ∂ν) = E s * (∫ r, G r ∂ν) - ∫ r, E r * G r ∂ν := by
    simp_rw [sub_mul]
    rw [integral_sub (hGi.const_mul _) hEG, integral_const_mul]
  rw [hs]
  ring

/-- A time-dependent integrating factor commutes with the bounded physical
mild heat equation, with source (E'u+Eg). -/
theorem mildHeat_time_integratingFactor {f : ℝ → ℝ} (hf : Measurable f)
    {g u : ℝ × ℝ → ℝ} (hg : Measurable g) (hu : Measurable u)
    {E L : ℝ → ℝ} (hE : Measurable E) (hL : Measurable L)
    {a s M N B P Q : ℝ} (has : a ≤ s) (hN₀ : 0 ≤ N) (hP₀ : 0 ≤ P) (hQ₀ : 0 ≤ Q)
    (hM : ∀ y, |f y| ≤ M) (hN : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ N)
    (hB : ∀ v ∈ Icc a s, ∀ y, |u (v, y)| ≤ B)
    (hP : ∀ v ∈ Ioo a s, |E v| ≤ P) (hQ : ∀ v ∈ Ioo a s, |L v| ≤ Q)
    (hc : ContinuousOn L (Icc a s)) (hd : ∀ v ∈ Icc a s, HasDerivAt E (L v) v)
    (hEq : ∀ v ∈ Icc a s, ∀ y, u (v, y) = heatFlow f (v - a) y + heatDuhamel g a v y)
    (x : ℝ) :
    E s * u (s, x) = heatFlow (fun y => E a * f y) (s - a) x +
      heatDuhamel (fun p => L p.1 * u p + E p.1 * g p) a s x := by
  let G (v : ℝ) := heatFlow (fun y => g (v, y)) (s - v) x
  have hG : Measurable G := (measurable_heatFlow_source_varying hg s).comp
    (measurable_const.prodMk measurable_id)
  have hbG (v : ℝ) (hv : v ∈ Ioo a s) : |G v| ≤ N :=
    abs_heatFlow_le (hg.comp (measurable_const.prodMk measurable_id)) (hN v hv) _ _
  rw [hEq s ⟨has, le_rfl⟩ x, heatFlow_const_mul]
  change E s * (heatFlow f (s - a) x + ∫ v in Ioo a s, G v) = _
  rw [primitive_integratingFactor hG hE hL has hN₀ hQ₀ hP₀ hbG hQ hP hc hd]
  unfold heatDuhamel
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have hmv : Measurable (fun y => u (v, y)) := hu.comp (measurable_const.prodMk measurable_id)
  have hmg : Measurable (fun y => g (v, y)) := hg.comp (measurable_const.prodMk measurable_id)
  have hbu (y : ℝ) : |L v * u (v, y)| ≤ |L v| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB v ⟨hv.1.le, hv.2.le⟩ y) (abs_nonneg _)
  have hbg (y : ℝ) : |E v * g (v, y)| ≤ |E v| * N := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hN v hv y) (abs_nonneg _)
  change L v * (heatFlow f (s - a) x + ∫ r in Ioo a v, G r) + E v * G v =
    heatFlow (fun y => L v * u (v, y) + E v * g (v, y)) (s - v) x
  rw [heatFlow_add_bounded (hmv.const_mul (L v)) (hmg.const_mul (E v)) hbu hbg,
    heatFlow_const_mul, heatFlow_const_mul,
    heatFlow_mildHeat hf hg hv.1.le hv.2.le hM
      (fun r hr => hN r ⟨hr.1, hr.2.trans hv.2⟩) (hEq v ⟨hv.1.le, hv.2.le⟩)]

end SBM
