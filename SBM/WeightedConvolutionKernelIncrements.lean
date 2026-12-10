import SBM.QuantitativeConvolutionIncrements
import Mathlib.MeasureTheory.Group.Prod

open MeasureTheory Set Filter

namespace SBM

private def convolutionSpatialShear (κ : ℝ) : SpaceTime ≃ᵐ SpaceTime where
  toFun p := (p.1, p.2 + κ * p.1)
  invFun p := (p.1, p.2 - κ * p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : SpaceTime => (p.1, p.2 + κ * p.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : SpaceTime => (p.1, p.2 - κ * p.1))
    fun_prop

private theorem measurePreserving_convolutionSpatialShear (κ : ℝ) :
    MeasurePreserving (convolutionSpatialShear κ) intensity intensity := by
  let e := convolutionSpatialShear κ
  refine ⟨e.measurable, Measure.ext fun A hA => ?_⟩
  rw [intensity_eq_prod, Measure.map_apply e.measurable hA,
    Measure.prod_apply (e.measurable hA), Measure.prod_apply hA]
  apply lintegral_congr
  intro r
  change (volume : Measure ℝ) ((fun z => z + κ * r) ⁻¹' ((fun z : ℝ => (r, z)) ⁻¹' A)) =
    volume ((fun z : ℝ => (r, z)) ⁻¹' A)
  have h := measurePreserving_add_right (volume : Measure ℝ) (κ * r)
  rw [← Measure.map_apply h.measurable (measurable_prodMk_left hA), h.map_eq]

private noncomputable def convolutionTiltAmplitude (κ t x v : ℝ) : ℝ :=
  Real.exp (κ * x + κ ^ 2 * (t - v) / 2)

private theorem exp_mul_convolutionKernel (κ t x : ℝ) (p : SpaceTime) :
    Real.exp (κ * p.2) * convolutionKernel t x p =
      convolutionTiltAmplitude κ t x p.1 *
        convolutionKernel t (x + κ * t) (convolutionSpatialShear κ p) := by
  by_cases hp : 0 < p.1 ∧ p.1 < t
  · change Real.exp (κ * p.2) * convolutionKernel t x p =
      convolutionTiltAmplitude κ t x p.1 * convolutionKernel t (x + κ * t) (p.1, p.2 + κ * p.1)
    have hpos : 0 < t - p.1 := sub_pos.mpr hp.2
    simp only [convolutionKernel, hp, if_true, heatKernel, hpos, convolutionTiltAmplitude]
    rw [show x + κ * t - (p.2 + κ * p.1) = x - p.2 + κ * (t - p.1) by ring]
    let r := t - p.1
    change Real.exp (κ * p.2) * ((Real.sqrt (2 * Real.pi * r))⁻¹ *
      Real.exp (-(x - p.2) ^ 2 / (2 * r))) =
      Real.exp (κ * x + κ ^ 2 * r / 2) * ((Real.sqrt (2 * Real.pi * r))⁻¹ *
        Real.exp (-(x - p.2 + κ * r) ^ 2 / (2 * r)))
    have he : κ * p.2 + -(x - p.2) ^ 2 / (2 * r) =
        κ * x + κ ^ 2 * r / 2 + -(x - p.2 + κ * r) ^ 2 / (2 * r) := by
      field_simp [show r ≠ 0 from hpos.ne']
      ring
    calc
      _ = (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (κ * p.2 + -(x - p.2) ^ 2 / (2 * r)) := by
        rw [Real.exp_add]
        ring
      _ = _ := by rw [he, Real.exp_add]; ring
  · simp [convolutionKernel, convolutionSpatialShear, hp]

private theorem abs_exp_sub_le {a b H : ℝ} (ha : a ≤ H) (hb : b ≤ H) :
    |Real.exp a - Real.exp b| ≤ Real.exp H * |a - b| := by
  suffices h : ∀ a b : ℝ, a ≤ b → b ≤ H →
      Real.exp b - Real.exp a ≤ Real.exp H * (b - a) by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
      exact h a b hab hb
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h b a hba ha
  intro a b hab hb
  have he : Real.exp b * Real.exp (a - b) = Real.exp a := by
    rw [← Real.exp_add, show b + (a - b) = a by ring]
  calc
    _ = Real.exp b * (1 - Real.exp (a - b)) := by rw [mul_sub, mul_one, he]
    _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (a - b)]) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab)

private theorem ae_time_nonneg_intensity : ∀ᵐ p ∂intensity, 0 ≤ p.1 := by
  rw [intensity]
  exact (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun _ hp => hp.1.le

private theorem sq_mul_add_mul_le {a b u v M N : ℝ}
    (ha : 0 ≤ a) (haM : a ≤ M) (hb : |b| ≤ N) :
    (a * u + b * v) ^ 2 ≤ 2 * M ^ 2 * u ^ 2 + 2 * N ^ 2 * v ^ 2 := by
  have ha' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haM 2) (sq_nonneg u)
  have hb' : b ^ 2 * v ^ 2 ≤ N ^ 2 * v ^ 2 := by
    rw [← sq_abs b]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg v)
  nlinarith only [ha', hb', sq_nonneg (a * u - b * v)]

private theorem sq_exp_convolutionKernel_sub_le {κ s t x y H : ℝ}
    (hx : κ * x + κ ^ 2 * t / 2 ≤ H) (hy : κ * y + κ ^ 2 * s / 2 ≤ H)
    (p : SpaceTime) (hp : 0 ≤ p.1) :
    (Real.exp (κ * p.2) * (convolutionKernel t x p - convolutionKernel s y p)) ^ 2 ≤
      2 * (Real.exp H) ^ 2 *
        (convolutionKernel t (x + κ * t) (convolutionSpatialShear κ p) -
          convolutionKernel s (y + κ * s) (convolutionSpatialShear κ p)) ^ 2 +
      2 * (Real.exp H * |κ * x + κ ^ 2 * t / 2 - (κ * y + κ ^ 2 * s / 2)|) ^ 2 *
        convolutionKernel s (y + κ * s) (convolutionSpatialShear κ p) ^ 2 := by
  let B := Real.exp H
  have hB : 0 ≤ B := (Real.exp_pos _).le
  let e := convolutionSpatialShear κ
  let A := convolutionTiltAmplitude κ t x
  let A' := convolutionTiltAmplitude κ s y
  let D := |κ * x + κ ^ 2 * t / 2 - (κ * y + κ ^ 2 * s / 2)|
  let K := convolutionKernel t (x + κ * t)
  let K' := convolutionKernel s (y + κ * s)
  let U (p : SpaceTime) := (K (e p) - K' (e p)) ^ 2
  let V (p : SpaceTime) := K' (e p) ^ 2
  let W (p : SpaceTime) := (Real.exp (κ * p.2) * (convolutionKernel t x p - convolutionKernel s y p)) ^ 2
  have hAmp (v : ℝ) (hv : 0 ≤ v) : 0 ≤ A v ∧ A v ≤ B := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    change κ * x + κ ^ 2 * (t - v) / 2 ≤ H
    nlinarith only [hx, mul_nonneg (sq_nonneg κ) hv]
  have hAmpDiff (v : ℝ) (hv : 0 ≤ v) : |A v - A' v| ≤ B * D := by
    have heq (w z : ℝ) : convolutionTiltAmplitude κ w z v =
        Real.exp (-(κ ^ 2 * v / 2)) * Real.exp (κ * z + κ ^ 2 * w / 2) := by
      rw [← Real.exp_add, convolutionTiltAmplitude]
      congr 1
      ring
    change |convolutionTiltAmplitude κ t x v - convolutionTiltAmplitude κ s y v| ≤ _
    rw [heq, heq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (abs_exp_sub_le hx hy) (Real.exp_pos _).le).trans ?_
    rw [mul_comm]
    exact mul_le_of_le_one_right (mul_nonneg hB (abs_nonneg _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hw : Real.exp (κ * p.2) * (convolutionKernel t x p - convolutionKernel s y p) =
      A p.1 * (K (e p) - K' (e p)) + (A p.1 - A' p.1) * K' (e p) := by
    rw [mul_sub, exp_mul_convolutionKernel, exp_mul_convolutionKernel]
    dsimp only [A, A', K, K', e]
    ring
  change W p ≤ 2 * B ^ 2 * U p + 2 * (B * D) ^ 2 * V p
  dsimp only [W, U, V]
  rw [hw]
  exact sq_mul_add_mul_le (hAmp p.1 hp).1 (hAmp p.1 hp).2 (hAmpDiff p.1 hp)

private theorem integral_of_sq_majorant {U V W : SpaceTime → ℝ} {c d : ℝ}
    (hU : Integrable U intensity) (hV : Integrable V intensity) (hW : Measurable W)
    (hW₀ : ∀ p, 0 ≤ W p)
    (hdom : ∀ᵐ p ∂intensity, W p ≤ c * U p + d * V p) :
    Integrable W intensity ∧ (∫ p, W p ∂intensity) ≤
      c * (∫ p, U p ∂intensity) + d * (∫ p, V p ∂intensity) := by
  have hmajor := (hU.const_mul c).add (hV.const_mul d)
  have hi : Integrable W intensity := hmajor.mono' hW.aestronglyMeasurable
    (hdom.mono fun p hp => by rwa [Real.norm_of_nonneg (hW₀ p)])
  refine ⟨hi, (integral_mono_ae hi hmajor hdom).trans_eq ?_⟩
  change (∫ p, c * U p + d * V p ∂intensity) = _
  rw [integral_add (hU.const_mul c) (hV.const_mul d), integral_const_mul, integral_const_mul]

private theorem exp_convolutionKernel_energy_le
    (κ : ℝ) {s t x y H : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : κ * x + κ ^ 2 * t / 2 ≤ H) (hy : κ * y + κ ^ 2 * s / 2 ≤ H) :
    let B := Real.exp H
    let δ' := |x + κ * t - (y + κ * s)| + Real.sqrt (t - s)
    let D := |κ * x + κ ^ 2 * t / 2 - (κ * y + κ ^ 2 * s / 2)|
    Integrable (fun p => (Real.exp (κ * p.2) *
      (convolutionKernel t x p - convolutionKernel s y p)) ^ 2) intensity ∧
    (∫ p, (Real.exp (κ * p.2) * (convolutionKernel t x p - convolutionKernel s y p)) ^ 2 ∂intensity) ≤
      2 * B ^ 2 * (8 * (Real.sqrt Real.pi)⁻¹ * δ') + 2 * (B * D) ^ 2 * (Real.sqrt s / Real.sqrt Real.pi) := by
  dsimp only
  let B := Real.exp H
  let e := convolutionSpatialShear κ
  let δ' := |x + κ * t - (y + κ * s)| + Real.sqrt (t - s)
  let D := |κ * x + κ ^ 2 * t / 2 - (κ * y + κ ^ 2 * s / 2)|
  let K := convolutionKernel t (x + κ * t)
  let K' := convolutionKernel s (y + κ * s)
  let U (p : SpaceTime) := (K (e p) - K' (e p)) ^ 2
  let V (p : SpaceTime) := K' (e p) ^ 2
  let W (p : SpaceTime) := (Real.exp (κ * p.2) * (convolutionKernel t x p - convolutionKernel s y p)) ^ 2
  have he := measurePreserving_convolutionSpatialShear κ
  have hUi : Integrable U intensity :=
    he.integrable_comp_of_integrable (g := fun p : SpaceTime => (K p - K' p) ^ 2)
      (integrable_sq_sub_convolutionKernel hs (hs.trans hst) (x + κ * t) (y + κ * s))
  have hVi : Integrable V intensity :=
    he.integrable_comp_of_integrable (g := fun p : SpaceTime => K' p ^ 2)
      (integrable_sq_convolutionKernel hs (y + κ * s))
  have hUi' : (∫ p, U p ∂intensity) ≤ 8 * (Real.sqrt Real.pi)⁻¹ * δ' := by
    rw [show (∫ p, U p ∂intensity) =
      ∫ p, (K p - K' p) ^ 2 ∂intensity from he.integral_comp' (fun p => (K p - K' p) ^ 2)]
    exact integral_sq_sub_convolutionKernel_joint_le hs hst _ _
  have hVi' : (∫ p, V p ∂intensity) = Real.sqrt s / Real.sqrt Real.pi := by
    rw [show (∫ p, V p ∂intensity) = ∫ p, K' p ^ 2 ∂intensity from
      he.integral_comp' (fun p => K' p ^ 2), integral_sq_convolutionKernel hs]
  have hmW : Measurable W :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      ((measurable_convolutionKernel t x).sub (measurable_convolutionKernel s y))).pow_const 2
  obtain ⟨hi, hbound⟩ := integral_of_sq_majorant (c := 2 * B ^ 2) (d := 2 * (B * D) ^ 2)
    hUi hVi hmW (fun _ => sq_nonneg _) (ae_time_nonneg_intensity.mono (sq_exp_convolutionKernel_sub_le hx hy))
  exact ⟨hi, hbound.trans (add_le_add (mul_le_mul_of_nonneg_left hUi' (by positivity))
    (mul_le_mul_of_nonneg_left hVi'.le (by positivity)))⟩

/-- Exponential weighting of the source coordinate preserves the
space and time increment powers on each observation box. -/
theorem exists_integral_sq_exp_convolutionKernel_joint_le
    (κ : ℝ) {T R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ {s t x y : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → |x| ≤ R → |y| ≤ R →
      Integrable (fun p => (Real.exp (κ * p.2) *
        (convolutionKernel t x p - convolutionKernel s y p)) ^ 2) intensity ∧
      (∫ p, (Real.exp (κ * p.2) * (convolutionKernel t x p - convolutionKernel s y p)) ^ 2 ∂intensity) ≤
        C * (|x - y| + Real.sqrt (t - s)) := by
  let H := |κ| * R + κ ^ 2 * T / 2
  let B := Real.exp H
  let P := |κ| + κ ^ 2 * Real.sqrt T / 2
  let S := 2 * R + Real.sqrt T
  let C := (2 * B ^ 2) * (8 * (Real.sqrt Real.pi)⁻¹ * (1 + |κ| * Real.sqrt T)) +
    (2 * B ^ 2) * (P ^ 2 * S) * (Real.sqrt T / Real.sqrt Real.pi)
  have hB : 0 ≤ B := (Real.exp_pos _).le
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s t x y hs hst htT hx hy
  let δ := |x - y| + Real.sqrt (t - s)
  let δ' := |x + κ * t - (y + κ * s)| + Real.sqrt (t - s)
  let D := |κ * x + κ ^ 2 * t / 2 - (κ * y + κ ^ 2 * s / 2)|
  have hδ : 0 ≤ δ := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hStep : t - s ≤ Real.sqrt T * Real.sqrt (t - s) := by
    calc
      _ = Real.sqrt (t - s) * Real.sqrt (t - s) := by
        rw [← pow_two, Real.sq_sqrt (sub_nonneg.mpr hst)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  have hδS : δ ≤ S := by
    have hd : |x - y| ≤ 2 * R := (abs_sub x y).trans (by linarith)
    exact add_le_add hd (Real.sqrt_le_sqrt (by linarith))
  have hδ' : δ' ≤ (1 + |κ| * Real.sqrt T) * δ := by
    dsimp only [δ', δ]
    rw [show x + κ * t - (y + κ * s) = (x - y) + κ * (t - s) by ring]
    have hm := mul_le_mul_of_nonneg_left hStep (abs_nonneg κ)
    have hb := abs_add_le (x - y) (κ * (t - s))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)] at hb
    nlinarith only [hm, hb, mul_nonneg (mul_nonneg (abs_nonneg κ) (Real.sqrt_nonneg T)) (abs_nonneg (x - y))]
  have hD : D ≤ P * δ := by
    dsimp only [D, P, δ]
    rw [show κ * x + κ ^ 2 * t / 2 - (κ * y + κ ^ 2 * s / 2) =
        κ * (x - y) + (κ ^ 2 / 2) * (t - s) by ring]
    have hb := abs_add_le (κ * (x - y)) ((κ ^ 2 / 2) * (t - s))
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ κ ^ 2 / 2) (sub_nonneg.mpr hst))] at hb
    nlinarith only [hb, mul_le_mul_of_nonneg_left hStep (by positivity : 0 ≤ κ ^ 2 / 2),
      mul_nonneg (abs_nonneg κ) (Real.sqrt_nonneg (t - s)),
      mul_nonneg (by positivity : 0 ≤ κ ^ 2 * Real.sqrt T / 2) (abs_nonneg (x - y))]
  have hDsq : D ^ 2 ≤ P ^ 2 * S * δ := by
    calc
      _ ≤ (P * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hD 2
      _ = P ^ 2 * (δ * δ) := by ring
      _ ≤ P ^ 2 * (S * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδS hδ) (sq_nonneg _)
      _ = _ := by ring
  have hExp (v z : ℝ) (hv : v ≤ T) (hz : |z| ≤ R) :
      κ * z + κ ^ 2 * v / 2 ≤ H := by
    have hmul : κ * z ≤ |κ| * R := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _))
    have htm := mul_le_mul_of_nonneg_left hv (sq_nonneg κ)
    dsimp [H]
    linarith

  obtain ⟨hi, h⟩ := exp_convolutionKernel_energy_le κ hs hst (hExp t x htT hx)
    (hExp s y (hst.trans htT) hy)
  refine ⟨hi, h.trans ?_⟩
  change 2 * B ^ 2 * (8 * (Real.sqrt Real.pi)⁻¹ * δ') +
    2 * (B * D) ^ 2 * (Real.sqrt s / Real.sqrt Real.pi) ≤ C * δ
  have hSV : Real.sqrt s / Real.sqrt Real.pi ≤ Real.sqrt T / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hst.trans htT)) (Real.sqrt_nonneg _)
  have hu := mul_le_mul_of_nonneg_left hδ' (by positivity : 0 ≤ 2 * B ^ 2 * (8 * (Real.sqrt Real.pi)⁻¹))
  have hv := mul_le_mul_of_nonneg_left hDsq (by positivity : 0 ≤ 2 * B ^ 2 * (Real.sqrt T / Real.sqrt Real.pi))
  have hv' := mul_le_mul_of_nonneg_left hSV (by positivity : 0 ≤ 2 * (B * D) ^ 2)
  dsimp only [C]
  nlinarith only [hu, hv, hv']

/-- An exponential absolute spatial weight in the deterministic kernel
energy costs a box-dependent constant and preserves both Hölder powers. -/
theorem exists_integral_weighted_sq_convolutionKernel_joint_le
    (w : ℝ) {T R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ {s t x y : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → |x| ≤ R → |y| ≤ R →
      Integrable (fun p => Real.exp (w * |p.2|) *
        (convolutionKernel t x p - convolutionKernel s y p) ^ 2) intensity ∧
      (∫ p, Real.exp (w * |p.2|) *
        (convolutionKernel t x p - convolutionKernel s y p) ^ 2 ∂intensity) ≤
        C * (|x - y| + Real.sqrt (t - s)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_sq_exp_convolutionKernel_joint_le (T := T) (w / 2) hR
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_sq_exp_convolutionKernel_joint_le (T := T) (-(w / 2)) hR
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro s t x y hs hst htT hx hy
  obtain ⟨i₁, hb₁⟩ := h₁ hs hst htT hx hy
  obtain ⟨i₂, hb₂⟩ := h₂ hs hst htT hx hy
  let K (p : SpaceTime) := convolutionKernel t x p - convolutionKernel s y p
  let X (p : SpaceTime) := (Real.exp (w / 2 * p.2) * K p) ^ 2
  let Y (p : SpaceTime) := (Real.exp (-(w / 2) * p.2) * K p) ^ 2
  let Z (p : SpaceTime) := Real.exp (w * |p.2|) * K p ^ 2
  have hdom (p : SpaceTime) : Z p ≤ X p + Y p := by
    dsimp only [Z, X, Y]
    by_cases hp : 0 ≤ p.2
    · rw [abs_of_nonneg hp]
      have he : (Real.exp (w / 2 * p.2) * K p) ^ 2 = Real.exp (w * p.2) * K p ^ 2 := by
        rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
          show w / 2 * p.2 + w / 2 * p.2 = w * p.2 by ring]
      rw [he]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [abs_of_neg (lt_of_not_ge hp)]
      have he : (Real.exp (-(w / 2) * p.2) * K p) ^ 2 = Real.exp (w * -p.2) * K p ^ 2 := by
        rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
          show -(w / 2) * p.2 + -(w / 2) * p.2 = w * -p.2 by ring]
      rw [he]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hmZ : Measurable Z :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd.abs)).mul
      (((measurable_convolutionKernel t x).sub (measurable_convolutionKernel s y)).pow_const 2))
  have hZ : Integrable Z intensity :=
    (i₁.add i₂).mono' hmZ.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact hdom p)
  refine ⟨hZ, (integral_mono hZ (i₁.add i₂) hdom).trans ?_⟩
  rw [show (∫ p, (X + Y) p ∂intensity) = (∫ p, X p ∂intensity) + ∫ p, Y p ∂intensity from integral_add i₁ i₂,
    add_mul]
  exact add_le_add hb₁ hb₂

/-- The root of the weighted kernel energy has the archived spatial
one-half and temporal one-quarter powers. -/
theorem exists_weighted_convolutionKernel_joint_rootEnergy_le
    (w : ℝ) {T R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ {s t x y : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → |x| ≤ R → |y| ≤ R →
      Real.sqrt (∫ p, Real.exp (w * |p.2|) *
        (convolutionKernel t x p - convolutionKernel s y p) ^ 2 ∂intensity) ≤
        C * (Real.sqrt |x - y| + (t - s) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_integral_weighted_sq_convolutionKernel_joint_le (T := T) w hR
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro s t x y hs hst ht hx hy
  have hhalf : Real.sqrt (Real.sqrt (t - s)) = (t - s) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow (Real.sqrt (t - s)), Real.sqrt_eq_rpow (t - s),
      ← Real.rpow_mul (sub_nonneg.mpr hst), show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
  have hsplit : Real.sqrt (|x - y| + Real.sqrt (t - s)) ≤
      Real.sqrt |x - y| + Real.sqrt (Real.sqrt (t - s)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    nlinarith [Real.sq_sqrt (abs_nonneg (x - y)), Real.sq_sqrt (Real.sqrt_nonneg (t - s)),
      mul_nonneg (Real.sqrt_nonneg |x - y|) (Real.sqrt_nonneg (Real.sqrt (t - s)))]
  calc
    _ ≤ Real.sqrt (C * (|x - y| + Real.sqrt (t - s))) := Real.sqrt_le_sqrt (h hs hst ht hx hy).2
    _ ≤ _ := by
      rw [Real.sqrt_mul hC, ← hhalf]
      exact mul_le_mul_of_nonneg_left hsplit (Real.sqrt_nonneg _)

end SBM
