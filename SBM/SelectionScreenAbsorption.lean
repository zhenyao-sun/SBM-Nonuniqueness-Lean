import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM.SelectionScreenAbsorption

variable {A : Type*} [MeasurableSpace A]

private theorem iSup_square {f : ℕ → ℝ≥0∞} (hf : Monotone f) :
    (⨆ n, f n)^2 = ⨆ n, (f n)^2 := by
  simp only [pow_two]
  refine le_antisymm ?_ ENNReal.iSup_mul_le
  rw [ENNReal.iSup_mul]
  simp only [ENNReal.mul_iSup]
  exact iSup₂_le fun i j => le_iSup_of_le (max i j)
    (mul_le_mul' (hf (le_max_left i j)) (hf (le_max_right i j)))

private theorem bounded_positive_fixed_point (κ : Kernel A A) {g w : A → ℝ≥0∞}
    (hg : Measurable g)
    (hupper : ∀ p, g p + ENNReal.ofReal (1/2 : ℝ) * (∫⁻ z, w z ^ 2 ∂κ p) ≤ w p) :
    ∃ H : A → ℝ≥0∞, Measurable H ∧ (∀ p, H p ≤ w p) ∧
      ∀ p, H p = g p + ENNReal.ofReal (1/2 : ℝ) * (∫⁻ z, H z ^ 2 ∂κ p) := by
  let T (v : A → ℝ≥0∞) (p : A) := g p + ENNReal.ofReal (1/2 : ℝ) * (∫⁻ z, v z ^ 2 ∂κ p)
  have hmT : Monotone T := fun u v huv p => by
    apply add_le_add_left
    exact mul_le_mul' le_rfl (lintegral_mono fun z => pow_le_pow_left' (huv z) 2)
  have hTmeas (v : A → ℝ≥0∞) (hv : Measurable v) : Measurable (T v) :=
    hg.add ((hv.pow_const 2).lintegral_kernel.const_mul _)
  let Hn (n : ℕ) : A → ℝ≥0∞ := T^[n] 0
  have hstep (n : ℕ) : Hn (n+1) = T (Hn n) := Function.iterate_succ_apply' T n 0
  have hmono : Monotone Hn := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact fun _ => bot_le
    | succ n ih =>
        calc
          Hn (n+1) = T (Hn n) := hstep n
          _ ≤ T (Hn (n+1)) := hmT ih
          _ = Hn (n+2) := (hstep (n+1)).symm
  have hmeas (n : ℕ) : Measurable (Hn n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => rw [hstep]; exact hTmeas _ ih
  have hbound (n : ℕ) : Hn n ≤ w := by
    induction n with
    | zero => exact fun _ => bot_le
    | succ n ih => rw [hstep]; exact (hmT ih).trans hupper
  let H (p : A) := ⨆ n, Hn n p
  refine ⟨H, Measurable.iSup hmeas, fun p => iSup_le (fun n => hbound n p), fun p => ?_⟩
  have hInt : (∫⁻ z, H z ^ 2 ∂κ p) = ⨆ n, ∫⁻ z, Hn n z ^ 2 ∂κ p := by
    simp only [H, iSup_square (fun z₁ z₂ hz => hmono hz _)]
    exact lintegral_iSup (fun n => (hmeas n).pow_const 2)
      (fun i j hij z => pow_le_pow_left' (hmono hij z) 2)
  rw [hInt, ENNReal.mul_iSup, ENNReal.add_iSup]
  change (⨆ n, Hn n p) = ⨆ n, T (Hn n) p
  simp_rw [← hstep]
  refine le_antisymm (iSup_le fun n => le_iSup_of_le n (hmono (Nat.le_succ n) p)) ?_
  exact iSup_le fun n => le_iSup (fun i => Hn i p) (n+1)

/-- The archived dominated-absorption iteration with an explicit small
positive tilt. The finite kernel mass need not be bounded uniformly.
The estimate on the square of the envelope supplies the finiteness needed
to recover a real valued mild identity. -/
theorem exists_dominated_screen_perturbation (κ : Kernel A A) {g w : A → ℝ}
    (hg : Measurable g) (hw : Measurable w) (hg₀ : ∀ p, 0 ≤ g p)
    (hw₀ : ∀ p, 0 ≤ w p) {c₁ c₂ tilt : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (htilt : 0 < tilt) (hsmall : c₂*(1+2*c₁)*tilt ≤ 1)
    (hlinear : ∀ p, g p ≤ c₁ * w p)
    (hsquare : ∀ p, (∫⁻ z, ENNReal.ofReal (w z ^ 2) ∂κ p) ≤ ENNReal.ofReal (c₂*w p)) :
    ∃ H : A → ℝ, Measurable H ∧ (∀ p, 0 ≤ H p ∧ H p ≤ (1+2*c₁)*tilt*w p) ∧
      ∀ p, Integrable (fun z => H z^2) (κ p) ∧
        H p = tilt*g p + (∫ z, H z^2 ∂κ p)/2 := by
  let a := (1+2*c₁)*tilt
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let G (p : A) := ENNReal.ofReal (tilt*g p)
  let W (p : A) := ENNReal.ofReal (a*w p)
  have hWsq (p : A) :
      (∫⁻ z, W z ^ 2 ∂κ p) ≤ ENNReal.ofReal (a^2*(c₂*w p)) := by
    have he (z : A) : W z ^ 2 = ENNReal.ofReal (a^2) * ENNReal.ofReal (w z^2) := by
      dsimp [W]
      rw [← ENNReal.ofReal_pow (mul_nonneg ha (hw₀ z)), mul_pow, ENNReal.ofReal_mul (sq_nonneg a)]
    simp_rw [he]
    rw [lintegral_const_mul _ (hw.pow_const 2).ennreal_ofReal, ENNReal.ofReal_mul (sq_nonneg a)]
    exact mul_le_mul' le_rfl (hsquare p)
  have hnum : tilt*c₁+a^2*c₂/2 ≤ a := by
    have hh : c₂*a ≤ 1 := by simpa [a, mul_assoc] using hsmall
    have h := mul_le_mul_of_nonneg_left hh ha
    have hleft : tilt*c₁ ≤ a/2 := by
      dsimp [a]
      nlinarith [htilt.le]
    nlinarith only [h, hleft]
  have hsup (p : A) : G p + ENNReal.ofReal (1/2 : ℝ) * (∫⁻ z, W z^2 ∂κ p) ≤ W p := by
    calc
      _ ≤ ENNReal.ofReal (tilt*(c₁*w p)) + ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (a^2*(c₂*w p)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlinear p) htilt.le))
          (mul_le_mul' le_rfl (hWsq p))
      _ = ENNReal.ofReal ((tilt*c₁+a^2*c₂/2)*w p) := by
        rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ)),
          ← ENNReal.ofReal_add (mul_nonneg htilt.le (mul_nonneg hc₁ (hw₀ p)))
            (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg a) (mul_nonneg hc₂ (hw₀ p))))]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hnum (hw₀ p))
  obtain ⟨J, hJ, hb, heq⟩ := bounded_positive_fixed_point κ
    (hg.const_mul tilt).ennreal_ofReal hsup
  have hjfin (p : A) : J p ≠ ∞ := ne_of_lt ((hb p).trans_lt ENNReal.ofReal_lt_top)
  let H (p : A) := (J p).toReal
  have hH (p : A) : ENNReal.ofReal (H p) = J p := ENNReal.ofReal_toReal (hjfin p)
  have hB (p : A) : H p ≤ a*w p :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb p)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg ha (hw₀ p)))
  refine ⟨H, hJ.ennreal_toReal, fun p => ⟨ENNReal.toReal_nonneg, hB p⟩, fun p => ?_⟩
  have he (z : A) : ENNReal.ofReal (H z^2) = J z^2 := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, hH]
  have hfin : (∫⁻ z, J z^2 ∂κ p) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono ?_) ((hWsq p).trans_lt ENNReal.ofReal_lt_top)
    exact fun z => pow_le_pow_left' (hb z) 2
  have hm : Measurable (fun z => H z ^ 2) := hJ.ennreal_toReal.pow_const 2
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => sq_nonneg _))).2
      (by simpa only [he] using hfin)⟩, ?_⟩
  have h := congrArg ENNReal.toReal (heq p)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by simp) hfin.ne), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2 : ℝ)),
    ENNReal.toReal_ofReal (mul_nonneg htilt.le (hg₀ p))] at h
  have hi := integral_eq_lintegral_of_nonneg_ae (ae_of_all (κ p) (fun z => sq_nonneg (H z))) hm.aestronglyMeasurable
  simp only [he] at hi
  rw [← hi] at h
  exact h.trans (by ring)


/-- A single strictly positive tilt meets both smallness conditions.
The two products encode the linear and quadratic envelope constants for
the prefix and the single-scale perturbations. -/
theorem exists_common_screen_tilt (Cprefix Csingle : ℝ) :
    ∃ tilt > (0 : ℝ), Cprefix*tilt ≤ 1 ∧ Csingle*tilt ≤ 1 := by
  let M := max 0 (max Cprefix Csingle)
  have hm : 0 ≤ M := le_max_left _ _
  have hpos : 0 < 1+M := by positivity
  refine ⟨(1+M)⁻¹, inv_pos.mpr hpos, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_one hpos]
    exact (le_max_left Cprefix Csingle).trans ((le_max_right 0 _).trans (by linarith))
  · rw [← div_eq_mul_inv, div_le_one hpos]
    exact (le_max_right Cprefix Csingle).trans ((le_max_right 0 _).trans (by linarith))

/-- Realize the absorption integral using the exact measurable
positive-time kernel density. The time sections are restricted to
`0 < r < s` and the resulting equation has the archived iterated
Lebesgue integral. At time zero its nonlinear term vanishes. -/
theorem exists_causal_screen_perturbation
    {K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} (hK : Measurable (Function.uncurry K))
    (hK₀ : ∀ p z, 0 ≤ K p z) {g w : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hw : Measurable w) (hg₀ : ∀ p, 0 ≤ g p)
    (hw₀ : ∀ p, 0 ≤ w p) {c₁ c₂ tilt : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (htilt : 0 < tilt) (hsmall : c₂*(1+2*c₁)*tilt ≤ 1)
    (hlinear : ∀ p, g p ≤ c₁*w p)
    (hsquare : ∀ s y, (∫⁻ r in Ioo 0 s, ∫⁻ z, ENNReal.ofReal
      (K (s,y) (r,z) * w (r,z)^2)) ≤ ENNReal.ofReal (c₂*w (s,y))) :
    ∃ H : ℝ × ℝ → ℝ, Measurable H ∧ (∀ p, 0 ≤ H p ∧ H p ≤ (1+2*c₁)*tilt*w p) ∧
      ∀ s y, H (s,y) = tilt*g (s,y) +
        (∫ r in Ioo 0 s, ∫ z, K (s,y) (r,z) * H (r,z)^2)/2 := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | 0 < p.2.1 ∧ p.2.1 < p.1.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_lt measurable_snd.fst measurable_fst.fst)
  let D := S.indicator (Function.uncurry K)
  have hD : Measurable D := hK.indicator hS
  let f (p z : ℝ × ℝ) := ENNReal.ofReal (D (p,z))
  have hf : Measurable (Function.uncurry f) := hD.ennreal_ofReal
  let κ₀ := Kernel.const (ℝ × ℝ) (volume.prod volume : Measure (ℝ × ℝ))
  let κ := κ₀.withDensity f
  have hd (p z : ℝ × ℝ) : 0 ≤ D (p,z) :=
    indicator_nonneg (fun v _ => hK₀ v.1 v.2) _
  have hprod (s : ℝ) :
      ((volume.prod volume : Measure (ℝ × ℝ)).restrict (Ioo 0 s ×ˢ univ)) =
        (volume.restrict (Ioo 0 s)).prod volume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hfub (s y : ℝ) (v : ℝ × ℝ → ℝ) (hv : Measurable v) :
      (∫⁻ z, ENNReal.ofReal (v z^2) ∂κ (s,y)) =
        ∫⁻ r in Ioo 0 s, ∫⁻ z, ENNReal.ofReal (K (s,y) (r,z) * v (r,z)^2) := by
    have hm : Measurable (fun z => K (s,y) z * v z^2) :=
      (hK.comp ((measurable_const (a := (s,y))).prodMk measurable_id)).mul (hv.pow_const 2)
    rw [Kernel.lintegral_withDensity κ₀ hf (s,y) (hv.pow_const 2).ennreal_ofReal]
    change (∫⁻ z, ENNReal.ofReal (D ((s,y),z)) * ENNReal.ofReal (v z^2)
      ∂(volume.prod volume)) = _
    have he (z : ℝ × ℝ) : ENNReal.ofReal (D ((s,y),z)) * ENNReal.ofReal (v z^2) =
        (Ioo 0 s ×ˢ univ).indicator (fun z => ENNReal.ofReal (K (s,y) z * v z^2)) z := by
      rw [← ENNReal.ofReal_mul (hd (s,y) z)]
      have hmemb : ((s,y),z) ∈ S ↔ z ∈ Ioo 0 s ×ˢ (univ : Set ℝ) := by simp [S]
      by_cases hz : ((s,y),z) ∈ S
      · dsimp only [D]
        rw [indicator_of_mem hz, indicator_of_mem (hmemb.mp hz)]
        rfl
      · dsimp only [D]
        rw [indicator_of_notMem hz, indicator_of_notMem (mt hmemb.mpr hz),
          zero_mul, ENNReal.ofReal_zero]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), hprod s,
      lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  obtain ⟨H, hH, hB, hEq⟩ := exists_dominated_screen_perturbation κ hg hw hg₀ hw₀
    hc₁ hc₂ htilt hsmall hlinear (fun p => (hfub p.1 p.2 w hw).trans_le (hsquare p.1 p.2))
  refine ⟨H,hH,hB,fun s y => ?_⟩
  have hR := (hEq (s,y)).1
  have hId := (hEq (s,y)).2
  have hm : Measurable (fun z => K (s,y) z * H z^2) :=
    (hK.comp ((measurable_const (a := (s,y))).prodMk measurable_id)).mul (hH.pow_const 2)
  have hnonneg (z : ℝ × ℝ) : 0 ≤ K (s,y) z * H z^2 := mul_nonneg (hK₀ _ _) (sq_nonneg _)
  have hF : Integrable (fun z => K (s,y) z * H z^2)
      ((volume.restrict (Ioo 0 s)).prod volume) := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg)).2 ?_⟩
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable, ← hfub s y H hH]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => sq_nonneg (H z)))).1 hR.2
  have he :
      (∫ z, H z^2 ∂κ (s,y)) = ∫ r in Ioo 0 s, ∫ z, K (s,y) (r,z) * H (r,z)^2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun z => sq_nonneg (H z)))
      (hH.pow_const 2).aestronglyMeasurable, hfub s y H hH, ← lintegral_prod _ hm.ennreal_ofReal.aemeasurable,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hm.aestronglyMeasurable, integral_prod _ hF]
  rw [he] at hId
  exact hId

end SBM.SelectionScreenAbsorption
