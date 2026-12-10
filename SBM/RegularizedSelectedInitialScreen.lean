import SBM.RegularizedSelectedScreenVariance
import SBM.SelectionRandomInitialScreen
import SBM.SelectionScreenInitialEnvelope

open Filter MeasureTheory ProbabilityTheory Set Finset
open SBM.SelectionInitialScreens SBM.SelectionPacking SBM.SelectionScreenInitialEnvelope

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The normalized screen of a field at one dyadic scale. -/
noncomputable def fieldDyadicScreen (b x : ℝ) (j : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∫ y, gaussianTest b (dyadicRadius j) x y * u y

private theorem dyadicRadius_inv_pow (j : ℕ) : dyadicRadius j = ((2 : ℝ)⁻¹) ^ j := by
  rw [dyadicRadius, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

private theorem gaussianScreen_integrable {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (x : ℝ) :
    Integrable (fun y => Real.exp (-b * (y - x) ^ 2 / d)) := by
  have h := (integrable_exp_neg_mul_sq (div_pos hb hd)).comp_sub_right x
  convert h using 1
  funext y
  congr 1
  ring

set_option maxHeartbeats 2800000 in
/-- The actual unforced continuation of a screened random start has
a uniform first-moment bound for the terminal dyadic prefix under the selected law. -/
theorem PrescribedRegularizedMildOn.selected_unforced_gaussian_prefix
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (n : ℕ) (htT : a + dyadicRadius n ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hb₀ : ∀ ω r x, r ∈ Ioc a (a + dyadicRadius n) → b ω r x = 0)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcmp : β * (1 + 2 * α) ≤ α)
    (hC : 0 ≤ C) (x : ℝ)
    (hu₀ : ∀ r ∈ Icc a (a + dyadicRadius n), ∀ᵐ ω ∂P[|E], ∀ y, 0 ≤ u ω r y)
    (hStart : ∀ᵐ ω ∂P[|E], ∀ k ≤ n,
      (∑ j ∈ range (k + 1), fieldDyadicScreen β x j (u ω a)) ≤ C * ((k : ℝ) + 1)) :
    let t := a + dyadicRadius n
    let Y (ω : Ω) := prefixScreen n (fun j => fieldDyadicScreen α x j (u ω t))
    Integrable Y P[|E] ∧ (∫ ω, Y ω ∂P[|E]) ≤
      C + Real.sqrt C / (1 - (Real.sqrt 2)⁻¹) := by
  intro t Y
  let Q := P[|E]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  let A (j : ℕ) (ω : Ω) := fieldDyadicScreen β x j (u ω a)
  let B (j : ℕ) (ω : Ω) := fieldDyadicScreen α x j (u ω t)
  let G (γ : ℝ) (j : ℕ) (y : ℝ) := Real.exp (-γ * (y - x) ^ 2 / dyadicRadius j)
  have hd (j : ℕ) : 0 < dyadicRadius j := by rw [dyadicRadius_inv_pow]; positivity
  have hat : a ≤ t := le_add_of_nonneg_right (hd n).le
  have hG (γ : ℝ) (j : ℕ) : Continuous (G γ j) :=
    Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const _)
  have hGI {γ : ℝ} (hγ : 0 < γ) (j : ℕ) : Integrable (G γ j) :=
    gaussianScreen_integrable hγ (hd j) x
  have hPair {γ r : ℝ} (hγ : 0 < γ) (hr : r ∈ Icc 0 T) (j : ℕ) :
      Integrable (fun p : Ω × ℝ => G γ j p.2 * u p.1 r p.2) (P.prod volume) :=
    U.integrable_spatial_pairing hr (hGI hγ j)
  have hNorm (γ : ℝ) (j : ℕ) (v : ℝ → ℝ) :
      fieldDyadicScreen γ x j v = (∫ y, G γ j y * v y) / dyadicRadius j := by
    unfold fieldDyadicScreen gaussianTest
    simp only [G, mul_assoc, integral_const_mul, div_eq_inv_mul]
  have hAI (j : ℕ) (_ : j ≤ n) : Integrable (A j) Q := by
    simp only [A, hNorm]
    exact (integrable_cond_initial_event hEP
      (hPair hβ ⟨ha.le, hat.trans htT⟩ j).integral_prod_left).div_const _
  have hNonneg {γ r : ℝ} (hr : r ∈ Icc a t) :
      ∀ᵐ ω ∂Q, ∀ j, 0 ≤ fieldDyadicScreen γ x j (u ω r) := by
    filter_upwards [hu₀ r hr] with ω hω
    intro j
    exact integral_nonneg fun y => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (hd j).le) (Real.exp_pos _).le) (hω y)
  have hBm (j : ℕ) : Measurable (B j) := by
    apply StronglyMeasurable.measurable
    change StronglyMeasurable (fun ω => ∫ y, gaussianTest α (dyadicRadius j) x y * u ω t y)
    exact ((((hG α j).measurable.const_mul (dyadicRadius j)⁻¹).comp measurable_snd).mul
      ((U.predictable.mono F.predictable_le le_rfl).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right'
  have hY : Measurable Y := by
    unfold Y prefixScreen
    refine Finset.measurable_range_sup'' (f := fun k ω =>
      (∑ j ∈ range (k + 1), B j ω) / ((k : ℝ) + 1)) fun k _ => ?_
    exact (Finset.measurable_fun_sum _ fun j _ => hBm j).div_const _
  have hY₀ : ∀ᵐ ω ∂Q, 0 ≤ Y ω := by
    filter_upwards [hNonneg (γ := α) ⟨hat, le_rfl⟩] with ω hω
    have hFirst : B 0 ω ≤ Y ω := by
      simpa only [Nat.zero_add, sum_range_one, Nat.cast_zero, zero_add, div_one] using
        (Finset.le_sup' (f := fun k => (∑ j ∈ range (k + 1), B j ω) / ((k : ℝ) + 1))
          (show 0 ∈ range (n + 1) by simp))
    exact (hω 0).trans hFirst
  have hOne (j : ℕ) (hj : j ≤ n) : ∃ R : Ω → ℝ, MemLp R 2 Q ∧
      (∀ᵐ ω ∂Q, B j ω ≤ A j ω + |R ω|) ∧
      (∫ ω, R ω ^ 2 ∂Q) ≤ (dyadicRadius n / dyadicRadius j) * ∫ ω, A j ω ∂Q := by
    let d := dyadicRadius j
    have hd₀ : 0 < d := hd j
    have hLag : t - a = dyadicRadius n := by dsimp [t]; ring
    have hLagLe : t - a ≤ d := by
      rw [hLag]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hj))
    obtain ⟨R, hR, hEq, hVar⟩ := U.selected_unforced_screen_variance hη ha hat htT
      hf hfI hb hbI hb₀ hE hEP (hG α j) (hGI hα j) (fun _ => (Real.exp_pos _).le)
      (fun y => Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hα.le) (sq_nonneg (y - x))) (hd j).le)) hu₀
    let Z (ω : Ω) := ∫ y, heatFlow (G α j) (t - a) y * u ω a y
    have hZI : Integrable Z Q := integrable_cond_initial_event hEP
      (U.integrable_spatial_pairing ⟨ha.le, hat.trans htT⟩
        (integrable_heatFlow_L1 (hGI hα j) _)).integral_prod_left
    have hZ : ∀ᵐ ω ∂Q, Z ω ≤ d * A j ω := by
      have hQ : Q ≪ P := cond_absolutelyContinuous
      filter_upwards [hu₀ a ⟨le_rfl, hat⟩, hQ.ae_le (hPair hβ ⟨ha.le, hat.trans htT⟩ j).prod_right_ae]
        with ω hω hI
      simp only [A, hNorm]
      rw [mul_div_cancel₀ _ hd₀.ne']
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun y => mul_nonneg
          (SelectionScreenedVariance.heatFlow_nonneg_of_nonneg (fun _ => (Real.exp_pos _).le) _ _) (hω y)
      · exact hI
      · exact ae_of_all _ fun y => mul_le_mul_of_nonneg_right
          (SelectionInitialLocalization.heatFlow_gaussian_screen_le hα hβ.le hcmp hd₀ hLagLe) (hω y)
    refine ⟨fun ω => R ω / d, by simpa only [div_eq_mul_inv] using hR.mul_const d⁻¹, ?_, ?_⟩
    · filter_upwards [hEq, hZ] with ω he hz
      simp only [B, hNorm, he, add_div]
      rw [abs_div, abs_of_pos hd₀]
      exact add_le_add ((div_le_iff₀ hd₀).2 (hz.trans_eq (mul_comm _ _)))
        (div_le_div_of_nonneg_right (le_abs_self _) hd₀.le)
    · simp_rw [div_pow, integral_div]
      apply (div_le_iff₀ (sq_pos_of_pos hd₀)).2
      have hMean := integral_mono_ae hZI ((hAI j hj).const_mul d) hZ
      change (∫ ω, Z ω ∂Q) ≤ ∫ ω, d * A j ω ∂Q at hMean
      rw [integral_const_mul] at hMean
      have hBound := hVar.trans (mul_le_mul_of_nonneg_left hMean (sub_nonneg.mpr hat))
      rw [hLag] at hBound
      refine hBound.trans_eq ?_
      change _ = (dyadicRadius n / d * ∫ ω, A j ω ∂Q) * d ^ 2
      field_simp [hd₀.ne']
  classical
  choose R hR using fun j : Fin (n + 1) => hOne j (Nat.le_of_lt_succ j.2)
  let E' (j : ℕ) : Ω → ℝ := if hj : j < n + 1 then R ⟨j, hj⟩ else 0
  apply expected_terminal_prefix_le_of_random_start n hC A B E' hAI
    ((hNonneg (γ := β) ⟨le_rfl, hat⟩).mono fun _ hω j _ => hω j) hStart
    _ _ _ hY hY₀
  · intro j hj
    simpa only [E', dif_pos (Nat.lt_succ_of_le hj)] using (hR ⟨j, Nat.lt_succ_of_le hj⟩).1
  · intro j hj
    simpa only [E', dif_pos (Nat.lt_succ_of_le hj), dyadicRadius_inv_pow] using
      (hR ⟨j, Nat.lt_succ_of_le hj⟩).2.2
  · have hAll := ae_all_iff.2 (fun j : Fin (n + 1) => (hR j).2.1)
    filter_upwards [hAll] with ω hω j hj
    simpa only [E', dif_pos (Nat.lt_succ_of_le hj)] using hω ⟨j, Nat.lt_succ_of_le hj⟩

end SBM
