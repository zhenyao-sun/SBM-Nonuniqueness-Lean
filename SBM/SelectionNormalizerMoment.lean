import SBM.SelectionLaplaceMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped ENNReal

open SBM.SelectionLimit SBM.SelectionLaplaceMoments

namespace SBM.SelectionNormalizerMoment

/-- Split at squared separation to integrate the time singularity in
the normalizer moment. The near-time estimate uses one exponential
power, which suffices throughout the archived exponent range. -/
theorem time_gaussian_rpow_bound {ell c d t : ℝ} (hell : 1 / 2 < ell) (hell' : ell < 1)
    (hc : 0 < c) (hd : 0 < d) :
    IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ) - ell) *
      Real.exp (-(c * d ^ 2 / r))) (Ioc 0 t) ∧
      (∫ r in Ioc 0 t, r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-(c * d ^ 2 / r))) ≤
        (1 / (c * (3 / 2 - ell)) + 1 / (ell - 1 / 2)) * d ^ (1 - 2 * ell) := by
  let p := -(1 / 2 : ℝ) - ell
  let h := d ^ 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hp : p < -1 := by dsimp [p]; linarith
  have hp' : -1 < p + 1 := by dsimp [p]; linarith
  let g := fun r : ℝ => (c * h)⁻¹ * r ^ (p + 1)
  let k := fun r : ℝ => r ^ p
  let F := fun r : ℝ => r ^ p * Real.exp (-(c * h / r))
  have hg : IntegrableOn g (Ioc 0 h) := by
    apply Integrable.const_mul
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hp')
  have hk : IntegrableOn k (Ioi h) := integrableOn_Ioi_rpow_of_lt hp hh
  let U := (Ioc 0 h).indicator g + (Ioi h).indicator k
  have hU : Integrable U := (hg.integrable_indicator measurableSet_Ioc).add (hk.integrable_indicator measurableSet_Ioi)
  have hU₀ : ∀ r, 0 ≤ U r := fun r => add_nonneg
    (indicator_nonneg (fun _ hr => mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _)) r)
    (indicator_nonneg (fun _ hr => Real.rpow_nonneg (hh.le.trans (le_of_lt hr)) _) r)
  have hbound (r : ℝ) (hr : 0 < r) : F r ≤ U r := by
    by_cases hl : r ≤ h
    · have hx : 0 < c * h / r := by positivity
      have he : Real.exp (-(c * h / r)) ≤ r / (c * h) := by
        rw [Real.exp_neg]
        have hle : c * h / r ≤ Real.exp (c * h / r) := by
          linarith only [Real.add_one_le_exp (c * h / r)]
        exact (inv_anti₀ hx hle).trans_eq (by rw [inv_div])
      rw [show U r = g r from by
        dsimp [U]
        rw [indicator_of_mem (show r ∈ Ioc 0 h from ⟨hr, hl⟩),
          indicator_of_notMem (show r ∉ Ioi h from fun hlt => (not_lt_of_ge hl) hlt), add_zero]]
      calc
        _ ≤ r ^ p * (r / (c * h)) := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hr.le _)
        _ = _ := by dsimp [g]; rw [Real.rpow_add hr, Real.rpow_one]; ring
    · rw [show U r = k r from by
        dsimp [U]
        rw [indicator_of_notMem (show r ∉ Ioc 0 h from fun hr' => hl hr'.2),
          indicator_of_mem (show r ∈ Ioi h from lt_of_not_ge hl), zero_add]]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hf₀ (r : ℝ) (hr : 0 < r) : 0 ≤ F r := mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  have hmF : Measurable F := by unfold F; fun_prop
  have hf : IntegrableOn F (Ioc 0 t) := by
    refine hU.integrableOn.mono' hmF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (Real.norm_of_nonneg (hf₀ r hr.1)).trans_le (hbound r hr.1)
  have hleft : (∫ r in Ioc 0 h, g r) = (c * h)⁻¹ * (h ^ (p + 2) / (p + 2)) := by
    dsimp only [g]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hh.le,
      integral_rpow (Or.inl hp'), Real.zero_rpow (by linarith : p + 1 + 1 ≠ 0),
      sub_zero, show p + 1 + 1 = p + 2 by ring]
  have hright : (∫ r in Ioi h, k r) = -(h ^ (p + 1)) / (p + 1) :=
    integral_Ioi_rpow_of_lt hp hh
  have hpow : h ^ (p + 1) = d ^ (1 - 2 * ell) := by
    dsimp [h, p]
    rw [← Real.rpow_natCast_mul hd.le]
    norm_num
    congr 1
    ring
  have hresult : (∫ r, U r) =
      (1 / (c * (3 / 2 - ell)) + 1 / (ell - 1 / 2)) * d ^ (1 - 2 * ell) := by
    dsimp only [U]
    rw [integral_add' (hg.integrable_indicator measurableSet_Ioc) (hk.integrable_indicator measurableSet_Ioi),
      integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi, hleft, hright,
      show p + 2 = (p + 1) + 1 by ring, Real.rpow_add hh, Real.rpow_one,
      show p + 1 + 1 = p + 2 by ring, hpow]
    dsimp [p]
    field_simp [hc.ne', hh.ne', show 3 / 2 - ell ≠ 0 by linarith,
      show ell - 1 / 2 ≠ 0 by linarith, show -(1 / 2 : ℝ) - ell + 1 ≠ 0 by linarith]
    ring_nf
    rw [show 1 - ell * 2 = -(-1 + ell * 2) by ring, inv_neg]
    ring
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ r in Ioc 0 t, U r :=
      integral_mono_ae hf hU.integrableOn ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hbound r hr.1)
    _ ≤ ∫ r, U r := setIntegral_le_integral hU (ae_of_all _ hU₀)
    _ = _ := hresult

/-- The off-diagonal spatial singularity is uniformly integrable
on the proposal window. The exponent must be strictly above -1. -/
theorem proposalWindow_distance_power {p x : ℝ} (hp : -1 < p) (hx : x ∈ Icc (-1 : ℝ) 1) :
    IntegrableOn (fun y : ℝ => |y - x| ^ p) (Icc (-1 : ℝ) 1) ∧
      (∫ y in Icc (-1 : ℝ) 1, |y - x| ^ p) ≤ 2 * ((2 : ℝ) ^ (p + 1) / (p + 1)) := by
  let f := fun y : ℝ => |y| ^ p
  have hpos : IntervalIntegrable f volume 0 2 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).2
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).1
      (intervalIntegral.intervalIntegrable_rpow' hp)).congr_fun (fun _ hy => ?_) measurableSet_Ioc
    simp only [f, abs_of_nonneg hy.1.le]
  have hneg : IntervalIntegrable f volume (-2) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (by finiteness)).1 hpos
    simpa only [f, abs_neg, neg_zero] using h.symm
  have hall : IntervalIntegrable f volume (-2) 2 := hneg.trans hpos
  have hshift := hall.comp_sub_right x
  have hsub : Icc (-1 : ℝ) 1 ⊆ Icc (-2 + x) (2 + x) :=
    Icc_subset_Icc (by linarith [hx.2]) (by linarith [hx.1])
  have hshift' := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (show -2 + x ≤ 2 + x by linarith)).1 hshift
  refine ⟨hshift'.mono_set hsub, ?_⟩
  have hhalf : (∫ y in (0 : ℝ)..2, f y) = (2 : ℝ) ^ (p + 1) / (p + 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = ∫ y in Ioc (0 : ℝ) 2, y ^ p :=
        setIntegral_congr_fun measurableSet_Ioc (fun y hy => by simp [f, abs_of_nonneg hy.1.le])
      _ = _ := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
          integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
  have hminus : (∫ y in (-2 : ℝ)..0, f y) = ∫ y in (0 : ℝ)..2, f y := by
    have h := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 2)
    simpa only [f, abs_neg, neg_zero] using h.symm
  change (∫ y in Icc (-1 : ℝ) 1, f (y - x)) ≤ _
  calc
    _ ≤ ∫ y in Icc (-2 + x) (2 + x), f (y - x) :=
      setIntegral_mono_set hshift' (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)
        hsub.eventuallyLE
    _ = ∫ y in (-2 : ℝ)..2, f y := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -2 + x ≤ 2 + x),
        intervalIntegral.integral_comp_sub_right, add_sub_cancel_right, add_sub_cancel_right]
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hneg hpos, hminus, hhalf]
      ring

/-- At every intermediate spatial point at least one insertion is
far from its source. The surviving insertion is integrated using
the propagator composition identity. Strengths are scaled in the
input profiles, so this applies directly to the mixed term. -/
theorem paired_sensitivity_time_le {r x y C c ell d₁ d₂ : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (K D₁ D₂ : ℝ → ℝ) (hK : ∀ z, 0 ≤ K z) (hD₁ : ∀ z, 0 ≤ D₁ z)
    (hD₂ : ∀ z, 0 ≤ D₂ z)
    (hG₁ : ∀ z, D₁ z ≤ C * r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-(c * (z - x) ^ 2 / r)))
    (hG₂ : ∀ z, D₂ z ≤ C * r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-(c * (z - y) ^ 2 / r)))
    (hI₁ : Integrable (fun z => K z * D₁ z)) (hI₂ : Integrable (fun z => K z * D₂ z))
    (hact₁ : (∫ z, K z * D₁ z) = d₁) (hact₂ : (∫ z, K z * D₂ z) = d₂) :
    (∫ z, K z * D₁ z * D₂ z) ≤
      (C * (d₁ + d₂)) * (r ^ (-(1 / 2 : ℝ) - ell) *
        Real.exp (-((c / 4) * |x - y| ^ 2 / r))) := by
  let W := C * r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-((c / 4) * |x - y| ^ 2 / r))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hfar (z a : ℝ) (h : |x - y| / 2 ≤ |z - a|) :
      C * r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-(c * (z - a) ^ 2 / r)) ≤ W := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    have hsq := pow_le_pow_left₀ (show 0 ≤ |x - y| / 2 by positivity) h 2
    rw [sq_abs] at hsq
    have hm := mul_le_mul_of_nonneg_left hsq hc
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ hr.le
    nlinarith only [hm]
  have hprod (z : ℝ) : K z * D₁ z * D₂ z ≤ W * (K z * D₁ z + K z * D₂ z) := by
    have htri : |x - y| ≤ |z - x| + |z - y| := by
      have h := abs_add_le (x - z) (z - y)
      rwa [sub_add_sub_cancel, abs_sub_comm x z] at h
    by_cases h : |x - y| / 2 ≤ |z - x|
    · have h1 := (hG₁ z).trans (hfar z x h)
      calc
        _ = D₁ z * (K z * D₂ z) := by ring
        _ ≤ W * (K z * D₂ z) := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hK z) (hD₂ z))
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (hK z) (hD₁ z))) hW
    · have h2 := (hG₂ z).trans (hfar z y (by linarith))
      calc
        _ = D₂ z * (K z * D₁ z) := by ring
        _ ≤ W * (K z * D₁ z) := mul_le_mul_of_nonneg_right h2 (mul_nonneg (hK z) (hD₁ z))
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (hK z) (hD₂ z))) hW
  calc
    _ ≤ ∫ z, W * (K z * D₁ z + K z * D₂ z) :=
      integral_mono_of_nonneg (ae_of_all _ (fun z => mul_nonneg
        (mul_nonneg (hK z) (hD₁ z)) (hD₂ z))) ((hI₁.add hI₂).const_mul _) (ae_of_all _ hprod)
    _ = _ := by rw [integral_const_mul, integral_add hI₁ hI₂, hact₁, hact₂]; dsimp [W]; ring

/-- Rescale the two ordinary strength derivatives in the
mixed propagator integrand. This gives the time envelope required
by the two-point moment with the exact power of the strength. -/
theorem scaled_sensitivity_envelope {q r x y C c ell d₁ d₂ : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (K D₁ D₂ : ℝ → ℝ) (hK : ∀ z, 0 ≤ K z) (hD₁ : ∀ z, 0 ≤ D₁ z)
    (hD₂ : ∀ z, 0 ≤ D₂ z)
    (hG₁ : ∀ z, q ^ (2 * ell) * D₁ z ≤
      C * r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-(c * (z - x) ^ 2 / r)))
    (hG₂ : ∀ z, q ^ (2 * ell) * D₂ z ≤
      C * r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-(c * (z - y) ^ 2 / r)))
    (hI₁ : Integrable (fun z => K z * D₁ z)) (hI₂ : Integrable (fun z => K z * D₂ z))
    (hact₁ : (∫ z, K z * D₁ z) = d₁) (hact₂ : (∫ z, K z * D₂ z) = d₂) :
    (q ^ (2 * ell)) ^ 2 * (∫ z, K z * D₁ z * D₂ z) ≤
      (C * (q ^ (2 * ell) * d₁ + q ^ (2 * ell) * d₂)) *
        (r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-((c / 4) * |x - y| ^ 2 / r))) := by
  let Q := q ^ (2 * ell)
  have hQ : 0 ≤ Q := Real.rpow_nonneg hq.le _
  have hchange (D : ℝ → ℝ) (z : ℝ) : K z * (Q * D z) = Q * (K z * D z) := by ring
  have hI (D : ℝ → ℝ) (hi : Integrable (fun z => K z * D z)) :
      Integrable (fun z => K z * (Q * D z)) := by
    simpa only [hchange] using hi.const_mul Q
  have hact (D : ℝ → ℝ) (d : ℝ) (hd : (∫ z, K z * D z) = d) :
      (∫ z, K z * (Q * D z)) = Q * d := by simp only [hchange, integral_const_mul, hd]
  rw [← integral_const_mul]
  have h := paired_sensitivity_time_le hr hC hc K
    (fun z => Q * D₁ z) (fun z => Q * D₂ z) hK
    (fun z => mul_nonneg hQ (hD₁ z)) (fun z => mul_nonneg hQ (hD₂ z))
    hG₁ hG₂ (hI _ hI₁) (hI _ hI₂) (hact _ _ hact₁) (hact _ _ hact₂)
  have he : (fun z => Q ^ 2 * (K z * D₁ z * D₂ z)) =
      fun z => K z * (Q * D₁ z) * (Q * D₂ z) := by ext z; ring
  rw [he]
  exact h.trans_eq (by ring)

/-- Use the mixed Laplace identity at two positive strengths and the
time envelope on the scaled mixed insertion. The estimate is only
needed off the spatial diagonal, which has zero area. -/
theorem two_point_density_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : ∀ᵐ w ∂μ, 0 ≤ X w) (hY₀ : ∀ᵐ w ∂μ, 0 ≤ Y w)
    (hXi : Integrable X μ) (hXY : Integrable (fun w => X w * Y w) μ)
    {q ell c d t P₁ P₂ H : ℝ}
    (hq : 0 < q) (hell : 1 / 2 < ell) (hell' : ell < 1)
    (hc : 0 < c) (hd : 0 < d) (hP₁ : 0 ≤ P₁) (hH : 0 ≤ H)
    {V : ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ} {D₂ : ℝ} {A : ℝ → ℝ}
    (hLap : ∀ r ≥ q, ∀ s ≥ q, (∫ w, Real.exp (-(r * X w + s * Y w)) ∂μ) =
      Real.exp (-V r s))
    (hD₁ : ∀ s ≥ q, HasDerivWithinAt (fun r => V r s) (D₁ s) (Ici q) q)
    (hD₂ : HasDerivWithinAt (V q) D₂ (Ici q) q)
    (hD₁₂ : HasDerivWithinAt D₁ (-(∫ r in Ioc 0 t, A r)) (Ici q) q)
    (hV : 0 ≤ V q q) (hD₁₀ : 0 ≤ D₁ q) (hD₂₀ : 0 ≤ D₂)
    (h₁ : q ^ (2 * ell) * D₁ q ≤ P₁) (h₂ : q ^ (2 * ell) * D₂ ≤ P₂)
    (hA : IntegrableOn A (Ioc 0 t)) (hA₀ : ∀ᵐ r ∂volume.restrict (Ioc 0 t), 0 ≤ A r)
    (hAb : ∀ r ∈ Ioc 0 t, (q ^ (2 * ell)) ^ 2 * A r ≤
      H * (r ^ (-(1 / 2 : ℝ) - ell) * Real.exp (-(c * d ^ 2 / r)))) :
    (q ^ (2 * ell)) ^ 2 * (∫ w, X w * Y w * Real.exp (-(q * X w + q * Y w)) ∂μ) ≤
      P₁ * P₂ + H * (1 / (c * (3 / 2 - ell)) + 1 / (ell - 1 / 2)) * d ^ (1 - 2 * ell) := by
  let Q := q ^ (2 * ell)
  have hQ₀ : 0 ≤ Q := Real.rpow_nonneg hq.le _
  have hQt : 0 ≤ Q ^ 2 := sq_nonneg _
  obtain ⟨hBi, hB⟩ := time_gaussian_rpow_bound (t := t) hell hell' hc hd
  have hAt : Q ^ 2 * (∫ r in Ioc 0 t, A r) ≤
      H * ((1 / (c * (3 / 2 - ell)) + 1 / (ell - 1 / 2)) * d ^ (1 - 2 * ell)) := by
    rw [← integral_const_mul]
    exact (integral_mono_ae (hA.const_mul _) (hBi.const_mul H)
      ((ae_restrict_mem measurableSet_Ioc).mono hAb)).trans (by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hB hH)
  rw [mixed_laplace_moment hX hY hX₀ hY₀ hXi hXY hq.le hq.le hLap hD₁ hD₂ hD₁₂]
  calc
    _ ≤ Q ^ 2 * (D₁ q * D₂ + ∫ r in Ioc 0 t, A r) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (add_nonneg (mul_nonneg hD₁₀ hD₂₀) (integral_nonneg_of_ae hA₀))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV))) hQt
    _ = (Q * D₁ q) * (Q * D₂) + Q ^ 2 * (∫ r in Ioc 0 t, A r) := by ring
    _ ≤ _ := (add_le_add (mul_le_mul h₁ h₂ (mul_nonneg hQ₀ hD₂₀) hP₁) hAt).trans_eq (by ring)

set_option maxHeartbeats 650000 in
/-- The off-diagonal two-point estimate supplies the uniform
second moment of the actual proposal normalizer by Fubini. -/
theorem densityNormalizer_second_moment
    [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]
    {Q : Measure WeightedProfile} [IsFiniteMeasure Q] {q ell A B : ℝ}
    (hq : 0 < q) (hell : ell < 1) (hB : 0 ≤ B)
    (hpair : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, x ≠ y →
      (∫ w, baseDensity q ell w x * baseDensity q ell w y ∂Q) ≤
        A + B * |y - x| ^ (1 - 2 * ell)) :
    (∫ w, densityNormalizer q ell w ^ 2 ∂Q) ≤
      4 * A + 4 * B * ((2 : ℝ) ^ (2 - 2 * ell) / (2 - 2 * ell)) := by
  let J := Icc (-1 : ℝ) 1
  let ν := (volume : Measure ℝ).restrict J
  let cap := q ^ (2 * ell) / q
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  let g₁ : WeightedProfile × (ℝ × ℝ) → WeightedProfile × ℝ := fun p => (p.1, p.2.1)
  let g₂ : WeightedProfile × (ℝ × ℝ) → WeightedProfile × ℝ := fun p => (p.1, p.2.2)
  let L : WeightedProfile × ℝ → ℝ := fun p => baseDensity q ell p.1 p.2
  let f := (L ∘ g₁) * (L ∘ g₂)
  have h₁ : Measurable g₁ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h₂ : Measurable g₂ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hL : Measurable L := (continuous_baseDensity q ell).measurable
  have hf : Measurable f := (hL.comp h₁).mul (hL.comp h₂)
  have hfn (p : WeightedProfile × (ℝ × ℝ)) : 0 ≤ f p :=
    mul_nonneg (baseDensity_bounds hq ell _ _).1 (baseDensity_bounds hq ell _ _).1
  have hfbound (p : WeightedProfile × (ℝ × ℝ)) : f p ≤ cap * cap :=
    mul_le_mul (baseDensity_bounds hq ell _ _).2 (baseDensity_bounds hq ell _ _).2
      (baseDensity_bounds hq ell _ _).1 hcap
  have hi : Integrable f (Q.prod (ν.prod ν)) :=
    (integrable_const (cap * cap)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hfn p)]; exact hfbound p)
  have hfirst : (∫ w, densityNormalizer q ell w ^ 2 ∂Q) =
      ∫ p, f p ∂Q.prod (ν.prod ν) := by
    rw [integral_prod _ hi]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      change densityNormalizer q ell w ^ 2 =
        ∫ p, baseDensity q ell w p.1 * baseDensity q ell w p.2 ∂ν.prod ν
      rw [integral_prod_mul, pow_two]
      rfl
  have hfinner : (∫ p, f p ∂Q.prod (ν.prod ν)) =
      ∫ x, ∫ y, ∫ w, f (w, (x, y)) ∂Q ∂ν ∂ν := by
    rw [integral_prod_symm _ hi, integral_prod _ hi.integral_prod_right]
  have hlen : ν.real univ = 2 := by
    dsimp [ν, J]
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hbound (x : ℝ) (hx : x ∈ J) :
      (∫ y, ∫ w, f (w, (x, y)) ∂Q ∂ν) ≤
        2 * A + B * (2 * ((2 : ℝ) ^ (2 - 2 * ell) / (2 - 2 * ell))) := by
    obtain ⟨hpowi, hpow⟩ := proposalWindow_distance_power
      (p := 1 - 2 * ell) (by linarith) hx
    have hOff : ∀ᵐ y ∂ν, x ≠ y := by
      have hn : ν ({x} : Set ℝ) = 0 :=
        le_antisymm ((Measure.restrict_le_self (s := J)) {x} |>.trans_eq (measure_singleton x)) bot_le
      exact (measure_eq_zero_iff_ae_notMem.mp hn).mono fun y hy h => hy (by simp [h])
    let g : WeightedProfile × ℝ → WeightedProfile × (ℝ × ℝ) := fun p => (p.1, (x, p.2))
    have hg : Measurable g := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hMeas : Measurable (f ∘ g) := hf.comp hg
    have hInt : Integrable (fun py : WeightedProfile × ℝ => f (py.1, (x, py.2))) (Q.prod ν) :=
      (integrable_const (cap * cap)).mono' hMeas.aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hfn (p.1, (x, p.2)))]; exact hfbound _)
    have hcmp : (∫ y, ∫ w, f (w, (x, y)) ∂Q ∂ν) ≤ ∫ y, A + B * |y - x| ^ (1 - 2 * ell) ∂ν := by
      refine integral_mono_ae hInt.integral_prod_right
        ((integrable_const A).add (hpowi.const_mul B)) ?_
      filter_upwards [ae_restrict_mem (s := J) measurableSet_Icc, hOff] with y hy hxy
      exact hpair x hx y hy hxy
    refine hcmp.trans ?_
    rw [integral_add (integrable_const A) (hpowi.const_mul B), integral_const,
      smul_eq_mul, hlen, integral_const_mul]
    rw [show 1 - 2 * ell + 1 = 2 - 2 * ell by ring] at hpow
    exact add_le_add_left (mul_le_mul_of_nonneg_left hpow hB) _
  rw [hfirst, hfinner]
  calc
    _ ≤ ∫ _x, (2 * A + B * (2 * ((2 : ℝ) ^ (2 - 2 * ell) / (2 - 2 * ell)))) ∂ν :=
      integral_mono_ae hi.integral_prod_right.integral_prod_left (integrable_const _)
        ((ae_restrict_mem (s := J) measurableSet_Icc).mono hbound)
    _ = _ := by rw [integral_const, smul_eq_mul, hlen]; ring

end SBM.SelectionNormalizerMoment
