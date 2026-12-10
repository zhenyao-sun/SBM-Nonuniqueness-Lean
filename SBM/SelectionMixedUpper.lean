import SBM.SelectionLaplaceMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open SBM.SelectionLaplaceMoments

namespace SBM.SelectionMixedUpper

/-- The time envelope for the strength derivative inserted away from
the original atom, at squared scale `a`. The case of coincident
insertions still has positive scale because `q > 0`. -/
noncomputable def offDiagonalEnvelope (ell a r : ℝ) : ℝ :=
  r ^ (-(1 / 2 : ℝ)) * min 1 ((a / r) ^ ell)

theorem offDiagonalEnvelope_nonneg {ell a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    0 ≤ offDiagonalEnvelope ell a r :=
  mul_nonneg (Real.rpow_nonneg hr _) (le_min zero_le_one (Real.rpow_nonneg (div_nonneg ha hr) _))

/-- The short-time heat singularity and the long-time spectral power
each integrate to a multiple of the insertion length scale. -/
theorem integral_offDiagonalEnvelope {ell a t : ℝ} (hell : 1 / 2 < ell) (ha : 0 < a) :
    IntegrableOn (offDiagonalEnvelope ell a) (Ioc 0 t) ∧
      (∫ r in Ioc 0 t, offDiagonalEnvelope ell a r) ≤
        (2 + 1 / (ell - 1 / 2)) * Real.sqrt a := by
  let p := -(1 / 2 : ℝ) - ell
  let S := fun r : ℝ => r ^ (-(1 / 2 : ℝ))
  let T := fun r : ℝ => a ^ ell * r ^ p
  let F := (Ioc 0 a).indicator S + (Ioi a).indicator T
  have hp : p < -1 := by dsimp [p]; linarith
  have hSi : IntegrableOn S (Ioc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hTi : IntegrableOn T (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt hp ha).const_mul _
  have hFi : Integrable F := (hSi.integrable_indicator measurableSet_Ioc).add
    (hTi.integrable_indicator measurableSet_Ioi)
  have hF₀ (r : ℝ) : 0 ≤ F r :=
    add_nonneg (indicator_nonneg (fun _ hr => Real.rpow_nonneg hr.1.le _) r)
      (indicator_nonneg (fun _ hr => mul_nonneg (Real.rpow_nonneg ha.le _)
        (Real.rpow_nonneg (ha.le.trans hr.le) _)) r)
  have henv (r : ℝ) (hr : 0 < r) : offDiagonalEnvelope ell a r ≤ F r := by
    by_cases hs : r ≤ a
    · have he : F r = S r := by
        simp [F, show r ∈ Ioc 0 a from ⟨hr, hs⟩,
          show r ∉ Ioi a from not_lt_of_ge hs]
      rw [he, offDiagonalEnvelope]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (min_le_left _ _)
    · have he : F r = T r := by
        have hmem : r ∈ Ioi a := lt_of_not_ge hs
        have hnot : r ∉ Ioc 0 a := fun h => hs h.2
        simp [F, hmem, hnot]
      rw [he, offDiagonalEnvelope]
      calc
        _ ≤ r ^ (-(1 / 2 : ℝ)) * ((a / r) ^ ell) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hr.le _)
        _ = T r := by
          dsimp [T, p]
          rw [Real.div_rpow ha.le hr.le, div_eq_mul_inv (a ^ ell) (r ^ ell), ← Real.rpow_neg hr.le,
            mul_left_comm, ← Real.rpow_add hr]
          congr 2
  have hm : Measurable (offDiagonalEnvelope ell a) := by unfold offDiagonalEnvelope; fun_prop
  have hi : IntegrableOn (offDiagonalEnvelope ell a) (Ioc 0 t) := by
    refine hFi.integrableOn.mono' hm.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
      (Real.norm_of_nonneg (offDiagonalEnvelope_nonneg ha.le hr.1.le)).trans_le (henv r hr.1)
  have hshort : (∫ r in Ioc 0 a, S r) = 2 * Real.sqrt a := by
    dsimp [S]
    rw [← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
      Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, Real.sqrt_eq_rpow]
    ring
  have hlong : (∫ r in Ioi a, T r) = Real.sqrt a / (ell - 1 / 2) := by
    have he : ell + (p + 1) = 1 / 2 := by dsimp [p]; ring
    rw [show ell - 1 / 2 = -(p + 1) by dsimp [p]; ring]
    dsimp only [T]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hp ha,
      show -(a ^ (p + 1)) / (p + 1) = a ^ (p + 1) / -(p + 1) by rw [div_neg, neg_div],
      ← mul_div_assoc, ← Real.rpow_add ha, he, ← Real.sqrt_eq_rpow]
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ r in Ioc 0 t, F r := integral_mono_ae hi hFi.integrableOn
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => henv r hr.1)
    _ ≤ ∫ r, F r := setIntegral_le_integral hFi (ae_of_all _ hF₀)
    _ = _ := by
      dsimp only [F]
      rw [integral_add' (hSi.integrable_indicator measurableSet_Ioc)
        (hTi.integrable_indicator measurableSet_Ioi), integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ioi, hshort, hlong]
      ring

/-- At terminal times at least one, the same pointwise envelope gives
a factor of the insertion length, uniformly over the terminal time. -/
theorem offDiagonalEnvelope_le_sqrt {ell a t : ℝ} (hell : 1 / 2 ≤ ell) (ha : 0 < a)
    (ht : 1 ≤ t) : offDiagonalEnvelope ell a t ≤ Real.sqrt a := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hpow : t ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have hg : 0 ≤ min 1 ((a / t) ^ ell) :=
    le_min zero_le_one (Real.rpow_nonneg (div_nonneg ha.le ht₀.le) _)
  refine (mul_le_of_le_one_left hg hpow).trans ?_
  by_cases h : 1 ≤ a
  · exact (min_le_left _ _).trans (by simpa using Real.sqrt_le_sqrt h)
  · have hsmall : a / t ≤ a := div_le_self ha.le ht
    calc
      _ ≤ (a / t) ^ ell := min_le_right _ _
      _ ≤ a ^ ell := Real.rpow_le_rpow (div_nonneg ha.le ht₀.le) hsmall (by linarith)
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge ha (le_of_not_ge h) hell

theorem sqrt_strength_offset_le {q d : ℝ} (hq : 0 < q) :
    Real.sqrt ((q⁻¹) ^ 2 + d ^ 2) ≤ q⁻¹ + |d| := by
  have hq' : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg hq' (abs_nonneg _), ?_⟩
  nlinarith [sq_abs d, mul_nonneg hq' (abs_nonneg d)]


/-- The centered derivative loses its entire strength factor under
terminal pairing against a nonnegative integrable initial density.
This uses only the upper kernel bound and terminal time at least one. -/
theorem centered_terminal_pair_le {q ell t K c x : ℝ}
    (hq : 0 < q) (hell : 0 ≤ ell) (ht : 1 ≤ t) (hK : 0 ≤ K) (hc : 0 ≤ c)
    {f D : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ w, 0 ≤ f w)
    (hD : Measurable D)
    (hDb : ∀ w, 0 ≤ D w ∧ D w ≤ K * t ^ (-(1 / 2 : ℝ)) *
      min 1 ((q ^ 2 * t) ^ (-ell)) * Real.exp (-(c * (w - x) ^ 2 / t))) :
    Integrable (fun w => f w * D w) ∧
      q ^ (2 * ell) * (∫ w, f w * D w) ≤ K * (∫ w, f w) := by
  let Q := q ^ (2 * ell)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hQ : 0 < Q := Real.rpow_pos_of_pos hq _
  have hcancel : Q * (q ^ 2 * t) ^ (-ell) = t ^ (-ell) := by
    dsimp [Q]
    rw [Real.mul_rpow (sq_nonneg q) ht₀.le, ← Real.rpow_natCast_mul hq.le]
    norm_num
    rw [Real.rpow_neg hq.le, ← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
  have hDb' (w : ℝ) : Q * D w ≤ K := by
    have he : Real.exp (-(c * (w - x) ^ 2 / t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hhalf : t ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
    have hell' : t ^ (-ell) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr hell)
    let a := K * t ^ (-(1 / 2 : ℝ))
    have ha : 0 ≤ a := mul_nonneg hK (Real.rpow_nonneg ht₀.le _)
    have hb : 0 ≤ (q ^ 2 * t) ^ (-ell) := Real.rpow_nonneg (by positivity) _
    have hb' : 0 ≤ min 1 ((q ^ 2 * t) ^ (-ell)) := le_min zero_le_one hb
    calc
      _ ≤ Q * (a * min 1 ((q ^ 2 * t) ^ (-ell)) * Real.exp (-(c * (w - x) ^ 2 / t))) :=
        mul_le_mul_of_nonneg_left (hDb w).2 hQ.le
      _ ≤ Q * (a * min 1 ((q ^ 2 * t) ^ (-ell))) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg ha hb') he) hQ.le
      _ ≤ Q * (a * ((q ^ 2 * t) ^ (-ell))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) ha) hQ.le
      _ = a * t ^ (-ell) := by rw [mul_left_comm Q, hcancel]
      _ ≤ _ := (mul_le_of_le_one_right ha hell').trans (mul_le_of_le_one_right hK hhalf)
  have hInt : Integrable (fun w => f w * D w) := by
    refine (hf.const_mul (K / Q)).mono' (hf.aestronglyMeasurable.mul hD.aestronglyMeasurable) ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (hf₀ w) (hDb w).1)]
      have hb' : D w ≤ K / Q := (le_div_iff₀ hQ).mpr ((mul_comm _ _).trans_le (hDb' w))
      simpa only [mul_comm (f w) (D w)] using mul_le_mul_of_nonneg_right hb' (hf₀ w)
  refine ⟨hInt, ?_⟩
  change Q * (∫ w, f w * D w) ≤ _
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono (hInt.const_mul Q) (hf.const_mul K) (fun w => ?_)
  change Q * (f w * D w) ≤ K * f w
  rw [mul_left_comm Q, mul_comm (f w)]
  exact mul_le_mul_of_nonneg_right (hDb' w) (hf₀ w)

/-- The off-diagonal pointwise bound also controls the terminal
pairing, with the same length scale as in the time integral. -/
theorem offDiagonal_terminal_pair_le {ell a t K : ℝ}
    (hell : 1 / 2 ≤ ell) (ha : 0 < a) (ht : 1 ≤ t) (hK : 0 ≤ K)
    {f E : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ w, 0 ≤ f w) (hE : Measurable E)
    (hEb : ∀ w, 0 ≤ E w ∧ E w ≤ K * offDiagonalEnvelope ell a t) :
    Integrable (fun w => f w * E w) ∧
      (∫ w, f w * E w) ≤ (K * (∫ w, f w)) * Real.sqrt a := by
  have hpoint (w : ℝ) : f w * E w ≤ (K * Real.sqrt a) * f w := by
    rw [mul_comm (K * Real.sqrt a)]
    exact mul_le_mul_of_nonneg_left ((hEb w).2.trans
      (mul_le_mul_of_nonneg_left (offDiagonalEnvelope_le_sqrt hell ha ht) hK)) (hf₀ w)
  have hi := hf.const_mul (K * Real.sqrt a)
  have hfi : Integrable (fun w => f w * E w) := by
    refine hi.mono' (hf.aestronglyMeasurable.mul hE.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ w) (hEb w).1)]
    exact hpoint w
  exact ⟨hfi, (integral_mono hfi hi hpoint).trans_eq (by rw [integral_const_mul]; ring)⟩


/-- Propagating the centered derivative preserves its terminal
pairing. Multiplying the resulting nonnegative spatial section by
the off-diagonal derivative gives the Duhamel upper bound. -/
theorem mixed_duhamel_integral_le {ell a t Q P K d : ℝ}
    (hell : 1 / 2 < ell) (ha : 0 < a) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hK : 0 ≤ K)
    {G E : ℝ → ℝ → ℝ}
    (hGm : Measurable (fun rw : ℝ × ℝ => G rw.1 rw.2))
    (hEm : Measurable (fun rw : ℝ × ℝ => E rw.1 rw.2))
    (hGi : ∀ r ∈ Ioc 0 t, Integrable (G r))
    (hG₀ : ∀ r ∈ Ioc 0 t, ∀ w, 0 ≤ G r w)
    (hE : ∀ r ∈ Ioc 0 t, ∀ w, 0 ≤ E r w ∧ E r w ≤ K * offDiagonalEnvelope ell a r)
    (hprop : ∀ r ∈ Ioc 0 t, (∫ w, G r w) = d)
    (hd : Q * d ≤ P) :
    Integrable (fun rw : ℝ × ℝ => G rw.1 rw.2 * E rw.1 rw.2)
      ((volume.restrict (Ioc 0 t)).prod volume) ∧
      Q * (∫ rw : ℝ × ℝ, G rw.1 rw.2 * E rw.1 rw.2 ∂((volume.restrict (Ioc 0 t)).prod volume)) ≤
        (P * K) * ((2 + 1 / (ell - 1 / 2)) * Real.sqrt a) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  have htime : ∀ᵐ r ∂ν, r ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  let A := fun rw : ℝ × ℝ => G rw.1 rw.2 * E rw.1 rw.2
  let J := fun r => ∫ w, A (r, w)
  let B := fun r => K * offDiagonalEnvelope ell a r
  have hAm : Measurable A := hGm.mul hEm
  obtain ⟨hBi, hB⟩ := integral_offDiagonalEnvelope (t := t) hell ha
  have hB₀ (r : ℝ) (hr : r ∈ Ioc 0 t) : 0 ≤ B r :=
    mul_nonneg hK (offDiagonalEnvelope_nonneg ha.le hr.1.le)
  have hA₀ (r : ℝ) (hr : r ∈ Ioc 0 t) (w : ℝ) : 0 ≤ A (r, w) :=
    mul_nonneg (hG₀ _ hr _) (hE _ hr _).1
  have hpoint (r : ℝ) (hr : r ∈ Ioc 0 t) (w : ℝ) : A (r, w) ≤ B r * G r w := by
    rw [mul_comm (B r)]
    exact mul_le_mul_of_nonneg_left (hE _ hr _).2 (hG₀ _ hr _)
  have hAi (r : ℝ) (hr : r ∈ Ioc 0 t) : Integrable (fun w => A (r, w)) := by
    have hm : Measurable (fun w => A (r, w)) := hAm.comp (measurable_const.prodMk measurable_id)
    refine ((hGi r hr).const_mul (B r)).mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hA₀ r hr w)]
    exact hpoint r hr w
  have hJ (r : ℝ) (hr : r ∈ Ioc 0 t) : 0 ≤ J r ∧ J r ≤ B r * d := by
    refine ⟨integral_nonneg (hA₀ r hr), ?_⟩
    exact (integral_mono (hAi r hr) ((hGi r hr).const_mul (B r)) (hpoint r hr)).trans_eq
      (by rw [integral_const_mul, hprop r hr])
  have hbd : Integrable (fun r => B r * d) ν := (hBi.const_mul K).mul_const d
  have hJi : Integrable J ν := by
    refine hbd.mono' hAm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [htime] with r hr
    rw [Real.norm_of_nonneg (hJ r hr).1]
    exact (hJ r hr).2
  have hAnorm : (fun r => ∫ w, ‖A (r, w)‖) =ᵐ[ν] J := by
    filter_upwards [htime] with r hr
    exact integral_congr_ae (ae_of_all _ fun w => Real.norm_of_nonneg (hA₀ r hr w))
  have hprod : Integrable A (ν.prod volume) :=
    (integrable_prod_iff hAm.aestronglyMeasurable).2
      ⟨htime.mono hAi, hJi.congr hAnorm.symm⟩
  refine ⟨hprod, ?_⟩
  change Q * (∫ rw, A rw ∂ν.prod volume) ≤ _
  rw [integral_prod A hprod, ← integral_const_mul]
  calc
    _ ≤ ∫ r, (P * K) * offDiagonalEnvelope ell a r ∂ν := by
      apply integral_mono_ae (hJi.const_mul Q) (hBi.const_mul (P * K))
      filter_upwards [htime] with r hr
      change Q * J r ≤ _
      calc
        _ ≤ Q * (B r * d) := mul_le_mul_of_nonneg_left (hJ r hr).2 hQ
        _ = (Q * d) * B r := by ring
        _ ≤ P * B r := mul_le_mul_of_nonneg_right hd (hB₀ r hr)
        _ = _ := by simp [B, mul_assoc]
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hB (mul_nonneg hP hK)


/-- The same-time mixed moment used in the two-time proposal proof.
The right derivative in the second atom is taken at zero strength.
The terminal derivatives are paired with the initial density `f`,
and `G` represents the product of the propagated weight and the
centered strength derivative. Its spatial integral is identified
by the semigroup identity. -/
theorem same_time_mixed_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : ∀ᵐ w ∂μ, 0 ≤ X w) (hY₀ : ∀ᵐ w ∂μ, 0 ≤ Y w)
    (hXi : Integrable X μ) (hXY : Integrable (fun w => X w * Y w) μ)
    {q ell t K₀ K₁ c x z : ℝ} (hq : 0 < q) (hell : 1 / 2 < ell) (ht : 1 ≤ t)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hc : 0 ≤ c)
    {f : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ w, 0 ≤ f w)
    {V : ℝ → ℝ → ℝ} {Dq : ℝ → ℝ}
    (hV₀ : 0 ≤ V q 0)
    (hLap : ∀ r ≥ q, ∀ s ≥ 0, (∫ w, Real.exp (-(r * X w + s * Y w)) ∂μ) =
      Real.exp (-V r s))
    (hDq : ∀ s ≥ 0, HasDerivWithinAt (fun r => V r s) (Dq s) (Ici q) q)
    {D : ℝ → ℝ} {E G : ℝ → ℝ → ℝ} (hD : Measurable D)
    (hDb : ∀ w, 0 ≤ D w ∧ D w ≤ K₀ * t ^ (-(1 / 2 : ℝ)) *
      min 1 ((q ^ 2 * t) ^ (-ell)) * Real.exp (-(c * (w - x) ^ 2 / t)))
    (hEm : Measurable (fun rw : ℝ × ℝ => E rw.1 rw.2))
    (hE : ∀ r ∈ Ioc 0 t, ∀ w, 0 ≤ E r w ∧
      E r w ≤ K₁ * offDiagonalEnvelope ell ((q⁻¹) ^ 2 + (z - x) ^ 2) r)
    (hDx : Dq 0 = ∫ w, f w * D w)
    (hEy : HasDerivWithinAt (V q) (∫ w, f w * E t w) (Ici 0) 0)
    (hGm : Measurable (fun rw : ℝ × ℝ => G rw.1 rw.2))
    (hGi : ∀ r ∈ Ioc 0 t, Integrable (G r))
    (hG₀ : ∀ r ∈ Ioc 0 t, ∀ w, 0 ≤ G r w)
    (hprop : ∀ r ∈ Ioc 0 t, (∫ w, G r w) = ∫ w, f w * D w)
    (hDeriv : HasDerivWithinAt Dq
      (-(∫ rw : ℝ × ℝ, G rw.1 rw.2 * E rw.1 rw.2
        ∂((volume.restrict (Ioc 0 t)).prod volume))) (Ici 0) 0) :
    Integrable (fun w => (q ^ (2 * ell) * X w * Real.exp (-(q * X w))) * Y w) μ ∧
      (∫ w, (q ^ (2 * ell) * X w * Real.exp (-(q * X w))) * Y w ∂μ) ≤
      (K₀ * (∫ w, f w) * K₁ * ((∫ w, f w) + (2 + 1 / (ell - 1 / 2)))) *
        (q⁻¹ + |z - x|) := by
  let Q := q ^ (2 * ell)
  let a := (q⁻¹) ^ 2 + (z - x) ^ 2
  let M := ∫ w, f w
  let C := 2 + 1 / (ell - 1 / 2)
  let P := K₀ * M
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  let A := fun rw : ℝ × ℝ => G rw.1 rw.2 * E rw.1 rw.2
  let d := ∫ w, f w * D w
  let e := ∫ w, f w * E t w
  let I := ∫ rw, A rw ∂ν.prod volume
  have hM : 0 ≤ M := integral_nonneg hf₀
  have hP : 0 ≤ P := mul_nonneg hK₀ hM
  have hQ : 0 ≤ Q := Real.rpow_nonneg hq.le _
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 ≤ C := add_nonneg (by norm_num) (div_nonneg zero_le_one (sub_pos.mpr hell).le)
  have htmem : t ∈ Ioc (0 : ℝ) t := ⟨zero_lt_one.trans_le ht, le_rfl⟩
  have hEt : Measurable (E t) := hEm.comp (measurable_const.prodMk measurable_id)
  have hd : Q * d ≤ P :=
    (centered_terminal_pair_le hq (by linarith) ht hK₀ hc hf hf₀ hD hDb).2
  have he : e ≤ (K₁ * M) * Real.sqrt a :=
    (offDiagonal_terminal_pair_le hell.le ha ht hK₁ hf hf₀ hEt (hE t htmem)).2
  obtain ⟨hIi, hI⟩ := mixed_duhamel_integral_le hell ha hQ hP hK₁ hGm hEm hGi hG₀ hE hprop hd
  have hd₀ : 0 ≤ d := integral_nonneg fun w => mul_nonneg (hf₀ w) (hDb w).1
  have he₀ : 0 ≤ e := integral_nonneg fun w => mul_nonneg (hf₀ w) (hE t htmem w).1
  have hI₀ : 0 ≤ I := by
    change 0 ≤ ∫ rw, A rw ∂ν.prod volume
    rw [integral_prod A hIi]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
      integral_nonneg fun w => mul_nonneg (hG₀ r hr w) (hE r hr w).1)
  have hm := mixed_laplace_moment hX hY hX₀ hY₀ hXi hXY hq.le le_rfl hLap hDq hEy hDeriv
  simp only [zero_mul, add_zero] at hm
  rw [hDx] at hm
  have hpm (w : Ω) : (Q * X w * Real.exp (-(q * X w))) * Y w =
      Q * (X w * Y w * Real.exp (-(q * X w))) := by ring
  refine ⟨?_, ?_⟩
  · simp_rw [show q ^ (2 * ell) = Q from rfl, hpm]
    exact (integrable_mul_laplace hXY hX hX₀ hq.le).const_mul Q
  calc
    _ = Q * (Real.exp (-V q 0) * (d * e + I)) := by
      simp_rw [show q ^ (2 * ell) = Q from rfl, hpm]
      rw [integral_const_mul, hm]
    _ ≤ Q * (d * e + I) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (add_nonneg (mul_nonneg hd₀ he₀) hI₀)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV₀))) hQ
    _ = (Q * d) * e + Q * I := by ring
    _ ≤ P * ((K₁ * M) * Real.sqrt a) + (P * K₁) * (C * Real.sqrt a) :=
      add_le_add (mul_le_mul hd he he₀ hP) hI
    _ = (P * K₁ * (M + C)) * Real.sqrt a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_strength_offset_le hq)
      (mul_nonneg (mul_nonneg hP hK₁) (add_nonneg hM hC))

end SBM.SelectionMixedUpper
