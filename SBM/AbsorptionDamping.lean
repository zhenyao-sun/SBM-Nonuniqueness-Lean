import SBM.HeatDuhamelSemigroup

open MeasureTheory Set
open scoped Topology

namespace SBM

private theorem integral_exp_derivative (K s : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ v in Ioo a b, K * Real.exp (K * (v - s))) =
      Real.exp (K * (b - s)) - Real.exp (K * (a - s)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro v _
    simpa only [mul_one, mul_comm (Real.exp _)] using
      (((hasDerivAt_id v).sub_const s).const_mul K).exp
  · exact (by fun_prop : Continuous (fun v => K * Real.exp (K * (v - s)))).intervalIntegrable _ _

private theorem integral_exp_primitive_swap {G : ℝ → ℝ} (hG : Measurable G) {a s K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hbound : ∀ v ∈ Ioo a s, |G v| ≤ M) :
    (∫ v in Ioo a s, (K * Real.exp (K * (v - s))) * ∫ r in Ioo a v, G r) =
      ∫ r in Ioo a s, (1 - Real.exp (K * (r - s))) * G r := by
  let S := Ioo a s
  let ν : Measure ℝ := volume.restrict S
  let L : ℝ → ℝ := fun v => K * Real.exp (K * (v - s))
  let H : ℝ × ℝ → ℝ := fun p => if p.2 < p.1 then L p.1 * G p.2 else 0
  have hL (v : ℝ) (hv : v ∈ S) : 0 ≤ L v ∧ L v ≤ K := by
    have he : Real.exp (K * (v - s)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr hv.2.le)
    exact ⟨mul_nonneg hK (Real.exp_pos _).le, by simpa using mul_le_mul_of_nonneg_left he hK⟩
  have hH : Measurable H := by
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    · exact ((by fun_prop : Measurable L).comp measurable_fst).mul (hG.comp measurable_snd)
    · exact measurable_const
  have hc₁ : Integrable (fun _ : ℝ => K) ν := integrableOn_const (by simp [S, Real.volume_Ioo])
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
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL p.1 hp).1]
      exact mul_le_mul (hL p.1 hp).2 (hbound p.2 hq) (abs_nonneg _) hK
    · simpa using mul_nonneg hK hM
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
      (∫ v, H (v, r) ∂ν) = (1 - Real.exp (K * (r - s))) * G r := by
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
        change (∫ v in Ioo r s, K * Real.exp (K * (v - s))) * G r = _
        rw [integral_exp_derivative K s hr.2.le, sub_self, mul_zero, Real.exp_zero]
  calc
    _ = ∫ v, (∫ r, H (v, r) ∂ν) ∂ν :=
      (setIntegral_congr_fun measurableSet_Ioo hvInt).symm
    _ = ∫ r, (∫ v, H (v, r) ∂ν) ∂ν := integral_integral_swap hInt
    _ = _ := setIntegral_congr_fun measurableSet_Ioo hrInt

private theorem exp_primitive_formula {G : ℝ → ℝ} (hG : Measurable G)
    {a s K M A : ℝ} (has : a ≤ s) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hbound : ∀ v ∈ Ioo a s, |G v| ≤ M) :
    Real.exp (K * (a - s)) * A +
      (∫ v in Ioo a s, Real.exp (K * (v - s)) * (K * (A + ∫ r in Ioo a v, G r) + G v)) =
        A + ∫ v in Ioo a s, G v := by
  let S := Ioo a s
  let ν : Measure ℝ := volume.restrict S
  let E : ℝ → ℝ := fun v => Real.exp (K * (v - s))
  let L : ℝ → ℝ := fun v => K * E v
  let U : ℝ → ℝ := fun v => ∫ r in Ioo a v, G r
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hL : Continuous L := continuous_const.mul hE
  have hEbound : ∀ᵐ v ∂ν, ‖E v‖ ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun v (hv : v ∈ S) => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr hv.2.le))
  have hGi : Integrable G ν :=
    (integrableOn_const (C := M) (by simp [S, Real.volume_Ioo])).mono' hG.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => by
        simpa only [Real.norm_eq_abs] using hbound v hv)
  have hEi : Integrable E ν :=
    (integrableOn_const (C := (1 : ℝ)) (by simp [S, Real.volume_Ioo])).mono'
      hE.aestronglyMeasurable hEbound
  have hUi : Integrable (fun v => L v * U v) ν := by
    have hU : Measurable U := by
      have hm : Measurable (fun p : ℝ × ℝ => if p.2 ∈ Ioo a p.1 then G p.2 else 0) :=
        Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)) (hG.comp measurable_snd) measurable_const
      have heq : U = fun v => ∫ r, if r ∈ Ioo a v then G r else 0 := by
        funext v
        dsimp only [U]
        rw [← integral_indicator measurableSet_Ioo]
        exact integral_congr_ae (ae_of_all _ fun r => by
          by_cases hr : r ∈ Ioo a v <;> simp [Set.indicator, hr])
      rw [heq]
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hUB (v : ℝ) (hv : v ∈ S) : |U v| ≤ M * (s - a) := by
      have hi : IntegrableOn G (Ioo a v) :=
        hGi.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hv.2.le) le_rfl)
      calc
        _ ≤ ∫ r in Ioo a v, |G r| := abs_integral_le_integral_abs
        _ ≤ ∫ _r in Ioo a v, M := by
          apply setIntegral_mono_on hi.abs (integrableOn_const (by simp [Real.volume_Ioo]))
            measurableSet_Ioo
          exact fun r hr => hbound r ⟨hr.1, hr.2.trans hv.2⟩
        _ = M * (v - a) := by
          simp [Real.volume_Ioo, measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.mpr hv.1.le), mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2.le _) hM
    refine (integrableOn_const (C := K * (M * (s - a)))
      (by simp [S, Real.volume_Ioo])).mono' (hL.measurable.mul hU).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioo, hEbound] with v hv he
    rw [Real.norm_eq_abs, abs_mul]
    have hLb : |L v| ≤ K := by simpa [L, abs_mul, abs_of_nonneg hK, ← Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left he hK
    exact mul_le_mul hLb (hUB v hv) (abs_nonneg _) hK
  have hLA : Integrable (fun v => L v * A) ν := (hEi.const_mul K).mul_const A
  have hEG : Integrable (fun v => E v * G v) ν := hGi.bdd_mul' hE.measurable.aestronglyMeasurable hEbound
  have hcomp : (∫ v, E v * (K * (A + U v) + G v) ∂ν) =
      (∫ v, L v * A ∂ν) + (∫ v, L v * U v ∂ν) + (∫ v, E v * G v ∂ν) := by
    have hi : Integrable (fun v => L v * A + L v * U v) ν := hLA.add hUi
    calc
      _ = ∫ v, (L v * A + L v * U v) + E v * G v ∂ν :=
        integral_congr_ae (ae_of_all _ fun v => by dsimp [L]; ring)
      _ = _ := by rw [integral_add hi hEG, integral_add hLA hUi]
  have hrest : (∫ v, (1 - E v) * G v ∂ν) = (∫ v, G v ∂ν) - ∫ v, E v * G v ∂ν := by
    simpa only [sub_mul, one_mul] using integral_sub hGi hEG
  change E a * A + (∫ v, E v * (K * (A + U v) + G v) ∂ν) = A + ∫ v, G v ∂ν
  rw [hcomp, integral_mul_const A L, integral_exp_primitive_swap hG hK hM hbound, hrest]
  have hEL : (∫ v, L v ∂ν) = 1 - E a := by
    simpa [L, E] using integral_exp_derivative K s has
  rw [hEL]
  ring

/-- Variation of constants with constant exponential damping for a bounded
mild heat evolution, proved using the free semigroup and Fubini. -/
theorem mildHeat_expDamping {f : ℝ → ℝ} (hf : Measurable f)
    {g u : ℝ × ℝ → ℝ} (hg : Measurable g) (hu : Measurable u)
    {a s K M N B : ℝ} (has : a ≤ s) (hK : 0 ≤ K) (hN₀ : 0 ≤ N)
    (hM : ∀ x, |f x| ≤ M) (hN : ∀ v ∈ Ioo a s, ∀ x, |g (v, x)| ≤ N)
    (hB : ∀ v ∈ Icc a s, ∀ x, |u (v, x)| ≤ B)
    (hEq : ∀ v ∈ Icc a s, ∀ y, u (v, y) = heatFlow f (v - a) y + heatDuhamel g a v y)
    (x : ℝ) :
    u (s, x) = Real.exp (K * (a - s)) * heatFlow f (s - a) x +
      ∫ v in Ioo a s, Real.exp (K * (v - s)) *
        heatFlow (fun y => K * u (v, y) + g (v, y)) (s - v) x := by
  let G : ℝ → ℝ := fun v => heatFlow (fun y => g (v, y)) (s - v) x
  have harg : Measurable (fun v : ℝ => (x, v)) := measurable_const.prodMk measurable_id
  have hG : Measurable G := (measurable_heatFlow_source_varying hg s).comp harg
  have hb (v : ℝ) (hv : v ∈ Ioo a s) : |G v| ≤ N :=
    abs_heatFlow_le (hg.comp (measurable_const.prodMk measurable_id)) (hN v hv) _ _
  calc
    _ = heatFlow f (s - a) x + ∫ v in Ioo a s, G v := hEq s ⟨has, le_rfl⟩ x
    _ = Real.exp (K * (a - s)) * heatFlow f (s - a) x +
        ∫ v in Ioo a s, Real.exp (K * (v - s)) *
          (K * (heatFlow f (s - a) x + ∫ r in Ioo a v, G r) + G v) :=
      (exp_primitive_formula hG has hK hN₀ hb).symm
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only
      have hv' : v ∈ Icc a s := ⟨hv.1.le, hv.2.le⟩
      have hmeasU : Measurable (fun y : ℝ => u (v, y)) :=
        hu.comp (measurable_const.prodMk measurable_id)
      have hmeasG : Measurable (fun y : ℝ => g (v, y)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      have hBU (y : ℝ) : |K * u (v, y)| ≤ K * B := by
        rw [abs_mul, abs_of_nonneg hK]
        exact mul_le_mul_of_nonneg_left (hB v hv' y) hK
      rw [heatFlow_add_bounded (hmeasU.const_mul K) hmeasG hBU (hN v hv), heatFlow_const_mul,
        heatFlow_mildHeat hf hg hv.1.le hv.2.le hM
          (fun r hr => hN r ⟨hr.1, hr.2.trans hv.2⟩) (hEq v hv')]

/-- Exact mass of the scalar damping kernel on a forward interval. -/
theorem integral_exp_damping {a s K : ℝ} (has : a ≤ s) (hK : 0 < K) :
    (∫ v in Ioo a s, Real.exp (K * (v - s))) =
      (1 - Real.exp (K * (a - s))) / K := by
  apply (eq_div_iff hK.ne').mpr
  rw [mul_comm, ← integral_const_mul, integral_exp_derivative K s has]
  simp

/-- Positivity for a bounded mild heat evolution with killing and nonnegative
forcing, obtained from constant damping and a uniform bound on the negative
part. The damping rate may dominate a signed killing rate. -/
theorem mildHeat_nonneg_of_dampedKilling {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ y, 0 ≤ f y) {u g c : ℝ × ℝ → ℝ} (hu : Measurable u) (hg : Measurable g)
    {a T κ C M N B : ℝ} (haT : a ≤ T) (hκ : 0 < κ) (hC : 0 ≤ C) (hN₀ : 0 ≤ N)
    (hsmall : C * ((1 - Real.exp (κ * (a - T))) / κ) < 1)
    (hM : ∀ y, |f y| ≤ M) (hB : ∀ v ∈ Icc a T, ∀ y, |u (v, y)| ≤ B)
    (hN : ∀ v ∈ Ioo a T, ∀ y, |g (v, y)| ≤ N)
    (hEq : ∀ v ∈ Icc a T, ∀ x, u (v, x) = heatFlow f (v - a) x + heatDuhamel g a v x)
    (hcoeff : ∀ v ∈ Ioo a T, ∀ y, κ - c (v, y) ∈ Icc 0 C)
    (hsource : ∀ v ∈ Ioo a T, ∀ y, -(c (v, y) * u (v, y)) ≤ g (v, y)) :
    ∀ s ∈ Icc a T, ∀ x, 0 ≤ u (s, x) := by
  let S := Icc a T ×ˢ (univ : Set ℝ)
  let A : Set ℝ := range (fun p : S => max 0 (-u p.val))
  let D := sSup A
  let p₀ : S := ⟨(a, 0), ⟨le_rfl, haT⟩, mem_univ _⟩
  have hne : A.Nonempty := ⟨_, mem_range_self p₀⟩
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, haT⟩ 0)
  have hBd : BddAbove A := by
    refine ⟨B, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact max_le hB₀ ((neg_le_abs _).trans (hB p.val.1 p.property.1 p.val.2))
  have hsup (p : ℝ × ℝ) (hp : p ∈ S) : max 0 (-u p) ≤ D :=
    le_csSup hBd ⟨⟨p, hp⟩, rfl⟩
  have hD : 0 ≤ D := (le_max_left _ _).trans (hsup p₀ p₀.property)
  let F : ℝ × ℝ → ℝ := fun p => κ * u p + g p
  have hF : Measurable F := (hu.const_mul κ).add hg
  have hcontr : D ≤ (C * ((1 - Real.exp (κ * (a - T))) / κ)) * D := by
    apply csSup_le hne
    rintro _ ⟨p, rfl⟩
    let s := p.val.1
    let x := p.val.2
    have hs : s ∈ Icc a T := p.property.1
    have hN' : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ N :=
      fun v hv => hN v ⟨hv.1, hv.2.trans_le hs.2⟩
    have hFB (v : ℝ) (hv : v ∈ Ioo a s) (y : ℝ) : |F (v, y)| ≤ κ * B + N := by
      have hv' : v ∈ Icc a T := ⟨hv.1.le, hv.2.le.trans hs.2⟩
      dsimp only [F]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg hκ.le]
      exact add_le_add (mul_le_mul_of_nonneg_left (hB v hv' y) hκ.le) (hN' v hv y)
    have hFL (v : ℝ) (hv : v ∈ Ioo a s) (y : ℝ) : -(C * D) ≤ F (v, y) := by
      have hv' : v ∈ Ioo a T := ⟨hv.1, hv.2.trans_le hs.2⟩
      have hl : -D ≤ u (v, y) := by
        have hh := hsup (v, y) ⟨⟨hv.1.le, hv'.2.le⟩, mem_univ y⟩
        linarith [ (le_max_right 0 (-u (v, y))).trans hh ]
      have hcoef := hcoeff v hv' y
      calc
        _ ≤ (κ - c (v, y)) * (-D) := by
          simpa only [mul_neg] using neg_le_neg (mul_le_mul_of_nonneg_right hcoef.2 hD)
        _ ≤ (κ - c (v, y)) * u (v, y) := mul_le_mul_of_nonneg_left hl hcoef.1
        _ ≤ _ := by dsimp only [F]; linarith [hsource v hv' y]
    have hlow (v : ℝ) (hv : v ∈ Ioo a s) :
        -(C * D) ≤ heatFlow (fun y => F (v, y)) (s - v) x := by
      rw [← heatFlow_const (-(C * D)) (s - v) x]
      exact heatFlow_mono_bounded measurable_const
        (hF.comp (measurable_const.prodMk measurable_id)) (fun _ => le_rfl)
        (hFB v hv) (hFL v hv) _ _
    let E : ℝ → ℝ := fun v => Real.exp (κ * (v - s))
    have hE : Measurable E := by dsimp [E]; fun_prop
    have hEb : ∀ᵐ v ∂(volume : Measure ℝ).restrict (Ioo a s), ‖E v‖ ≤ 1 :=
      (ae_restrict_mem measurableSet_Ioo).mono fun v hv => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hκ.le (sub_nonpos.mpr hv.2.le))
    have hEgg : IntegrableOn (fun v => E v * heatFlow (fun y => F (v, y)) (s - v) x) (Ioo a s) :=
      (integrableOn_heatFlow_source hF hFB x).bdd_mul' hE.aestronglyMeasurable hEb
    have hEI : IntegrableOn E (Ioo a s) :=
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioo])).mono'
        hE.aestronglyMeasurable hEb
    have hlower := setIntegral_mono_on (hEI.mul_const (-(C * D))) hEgg measurableSet_Ioo
      (fun v hv => mul_le_mul_of_nonneg_left (hlow v hv) (Real.exp_pos _).le)
    have hformula := mildHeat_expDamping hf hg hu hs.1 hκ.le hN₀ hM hN'
      (fun v hv => hB v ⟨hv.1, hv.2.trans hs.2⟩)
      (fun v hv => hEq v ⟨hv.1, hv.2.trans hs.2⟩) x
    have hlower' : -(C * D) * ((1 - Real.exp (κ * (a - s))) / κ) ≤ u (s, x) := by
      rw [integral_mul_const, integral_exp_damping hs.1 hκ] at hlower
      rw [hformula]
      rw [mul_comm (-(C * D))]
      exact hlower.trans (le_add_of_nonneg_left
        (mul_nonneg (Real.exp_pos _).le (heatFlow_nonneg_of_nonneg hf₀ _ _)))
    have hterm : (1 - Real.exp (κ * (a - s))) / κ ≤
        (1 - Real.exp (κ * (a - T))) / κ := by
      apply div_le_div_of_nonneg_right _ hκ.le
      exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hκ.le)) _
    have hEnd : 0 ≤ (1 - Real.exp (κ * (a - T))) / κ :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hκ.le (sub_nonpos.mpr haT)))) hκ.le
    change max 0 (-u (s, x)) ≤ _
    refine max_le (mul_nonneg (mul_nonneg hC hEnd) hD) ?_
    calc
      _ ≤ (C * D) * ((1 - Real.exp (κ * (a - s))) / κ) := by linarith
      _ ≤ (C * D) * ((1 - Real.exp (κ * (a - T))) / κ) :=
        mul_le_mul_of_nonneg_left hterm (mul_nonneg hC hD)
      _ = _ := by ring
  have hz : D = 0 := by
    rcases hD.eq_or_lt with h | h
    · exact h.symm
    · exact False.elim ((not_lt_of_ge hcontr) (by simpa using mul_lt_mul_of_pos_right hsmall h))
  intro s hs x
  have h := hsup (s, x) ⟨hs, mem_univ x⟩
  rw [hz] at h
  linarith [(le_max_right 0 (-u (s, x))).trans h]

end SBM
