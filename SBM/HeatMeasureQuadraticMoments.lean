import SBM.HeatMeasureMomentTransport

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace SBM

private theorem integrable_gaussian_shift_pow (a : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun z => (a + z) ^ n) (gaussianReal 0 v) := by
  simp_rw [add_pow a]
  exact integrable_finset_sum _ fun j _ =>
    ((integrable_gaussianReal_centered_pow v (n - j)).const_mul (a ^ j)).mul_const _

/-- On a measure of mass at most one, the squared quadratic moment
is bounded by the quartic moment. -/
theorem spatial_centered_second_sq_le_fourth {μ : Measure ℝ} (hμ₁ : μ univ ≤ 1)
    (c : ℝ) (hi₄ : Integrable (fun x => (x - c) ^ 4) μ) :
    (∫ x, (x - c) ^ 2 ∂μ) ^ 2 ≤ ∫ x, (x - c) ^ 4 ∂μ := by
  letI : IsFiniteMeasure μ := ⟨(hμ₁).trans_lt ENNReal.one_lt_top⟩
  have hLp : MemLp (fun x => (x - c) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (by
      simpa only [← pow_mul] using hi₄)
  have hL₀ : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const _
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ (fun x => sq_nonneg (x - c))) (ae_of_all _ fun _ => zero_le_one)
    (by simpa using hLp) (by simpa using hL₀)
  have hSq : (∫ x, (x - c) ^ 2 ∂μ) ^ 2 ≤ (∫ x, (x - c) ^ 4 ∂μ) * μ.real univ := by
    have h' : (∫ x, (x - c) ^ 2 ∂μ) ≤ Real.sqrt ((∫ x, (x - c) ^ 4 ∂μ)) * Real.sqrt (μ.real univ) := by
      simpa only [mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow, ← pow_mul,
        Nat.reduceMul, one_pow, integral_const, smul_eq_mul] using hCS
    have he := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) h' 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => by positivity),
      Real.sq_sqrt (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg)] at he
  exact hSq.trans (mul_le_of_le_one_right (integral_nonneg fun _ => by positivity)
    (by simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hμ₁))

/-- The transported second and fourth moments of a finite normalized
gap measure obey the Gaussian heat between observations. The fourth
moment propagates integrably from the initial spatial fourth moment. -/
theorem condExp_heat_measure_second_fourth
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ν μ : Ω → Measure ℝ} (hν : Measurable[m] ν) (hμ : Measurable[mΩ] μ)
    (hν₁ : ∀ ω, ν ω univ ≤ 1) (hμ₁ : ∀ ω, μ ω univ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (c : ℝ)
    (hTest : ∀ (v : ℝ → ℝ), Measurable v → (∀ x, 0 ≤ v x) → (∃ B : ℝ, ∀ x, |v x| ≤ B) →
      Q[(fun ω => ∫ x, v x ∂μ ω) | m] =ᵐ[Q] fun ω => ∫ x, heatFlow v s x ∂ν ω)
    (hνi : ∀ᵐ ω ∂Q, Integrable (fun x => (x - c) ^ 4) (ν ω))
    (hI : Integrable (fun ω => ∫ x, (x - c) ^ 4 ∂ν ω) Q) :
    let r₂ (ω : Ω) := ∫ x, (x - c) ^ 2 ∂ν ω
    let r₄ (ω : Ω) := ∫ x, (x - c) ^ 4 ∂ν ω
    let mass (ω : Ω) := (ν ω).real univ
    let R₂ (ω : Ω) := ∫ x, (x - c) ^ 2 ∂μ ω
    let R₄ (ω : Ω) := ∫ x, (x - c) ^ 4 ∂μ ω
    MemLp R₂ 2 Q ∧ Integrable R₄ Q ∧
      (∀ᵐ ω ∂Q, Integrable (fun x => (x - c) ^ 4) (μ ω)) ∧
      (Q[R₂ | m] =ᵐ[Q] fun ω => r₂ ω + s * mass ω) ∧
      (Q[R₄ | m] =ᵐ[Q] fun ω => r₄ ω + 6 * s * r₂ ω + 3 * s ^ 2 * mass ω) := by
  intro r₂ r₄ mass R₂ R₄
  letI : MeasurableSpace Ω := mΩ
  have hm₁ : Integrable mass Q := by
    have hme := ((Measure.measurable_coe MeasurableSet.univ).comp (hν.mono hm le_rfl)).ennreal_toReal
    exact (integrable_const (1 : ℝ)).mono' hme.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        change |(ν ω univ).toReal| ≤ 1
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hν₁ ω))
  have hLower {r : Measure ℝ} (hfin : r univ ≤ 1)
      (hi : Integrable (fun x => (x - c) ^ 4) r) :
      Integrable (fun x => (x - c) ^ 2) r ∧
      (∫ x, (x - c) ^ 2 ∂r) ≤ 1 + (∫ x, (x - c) ^ 4 ∂r) := by
    letI : IsFiniteMeasure r := ⟨hfin.trans_lt ENNReal.one_lt_top⟩
    have hi' : Integrable (fun x => 1 + (x - c) ^ 4) r := (integrable_const (1 : ℝ)).add hi
    have he (x : ℝ) : (x - c) ^ 2 ≤ 1 + (x - c) ^ 4 := by
      nlinarith [sq_nonneg ((x - c) ^ 2 - 1 / 2)]
    have h₂ := hi'.mono' (by fun_prop : AEStronglyMeasurable (fun x => (x - c) ^ 2) r)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he x)
    refine ⟨h₂, (integral_mono h₂ hi' he).trans ?_⟩
    rw [integral_add (integrable_const _) hi, integral_const, smul_eq_mul, mul_one]
    have hmR : r.real univ ≤ (1 : ℝ) := by
      simpa [measureReal_def] using (ENNReal.toReal_mono ENNReal.one_ne_top hfin)
    exact add_le_add_right hmR _
  have h₂i : ∀ᵐ ω ∂Q, Integrable (fun x => (x - c) ^ 2) (ν ω) :=
    hνi.mono fun ω hi => (hLower (hν₁ ω) hi).1
  have hMe {μ₀ : Ω → Measure ℝ} (hμ₀ : Measurable[mΩ] μ₀) (n : ℕ) (hn : Even n) :
      Measurable (fun ω => ∫ x, (x - c) ^ n ∂μ₀ ω) := by
    have he (ω : Ω) : (∫ x, (x - c) ^ n ∂μ₀ ω) =
        (∫⁻ x, ENNReal.ofReal ((x - c) ^ n) ∂μ₀ ω).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => hn.pow_nonneg _)
        (by fun_prop)
    simp_rw [he]
    exact ((Measure.measurable_lintegral (by fun_prop)).comp hμ₀).ennreal_toReal
  have hr₂ : Integrable r₂ Q :=
    ((integrable_const (1 : ℝ)).add hI).mono' (hMe (hν.mono hm le_rfl) 2 (by decide)).aestronglyMeasurable
      (hνi.mono fun ω hi => by
        change ‖r₂ ω‖ ≤ _
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        exact (hLower (hν₁ ω) hi).2)
  have hH₂ (ω : Ω) (hi : Integrable (fun x => (x - c) ^ 2) (ν ω)) :
      (∫ x, heatFlow (fun y => (y - c) ^ 2) s x ∂ν ω) = r₂ ω + s * mass ω := by
    letI : IsFiniteMeasure (ν ω) := ⟨(hν₁ ω).trans_lt ENNReal.one_lt_top⟩
    simp_rw [heatFlow_centered_sq c hs]
    rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul]
    exact congrArg (r₂ ω + ·) (mul_comm _ _)
  have hH₄ (ω : Ω) (hi : Integrable (fun x => (x - c) ^ 4) (ν ω))
      (hi₂ : Integrable (fun x => (x - c) ^ 2) (ν ω)) :
      (∫ x, heatFlow (fun y => (y - c) ^ 4) s x ∂ν ω) =
        r₄ ω + 6 * s * r₂ ω + 3 * s ^ 2 * mass ω := by
    letI : IsFiniteMeasure (ν ω) := ⟨(hν₁ ω).trans_lt ENNReal.one_lt_top⟩
    calc
      _ = ∫ x, ((x - c) ^ 4 + (6 * s) * (x - c) ^ 2) + 3 * s ^ 2 ∂ν ω := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by rw [heatFlow_centered_fourth c hs]; ring
      _ = (∫ x, (x - c) ^ 4 + (6 * s) * (x - c) ^ 2 ∂ν ω) +
          ∫ _ : ℝ, (3 * s ^ 2) ∂ν ω := integral_add (hi.add (hi₂.const_mul _)) (integrable_const _)
      _ = r₄ ω + 6 * s * r₂ ω + 3 * s ^ 2 * mass ω := by
        rw [integral_add hi (hi₂.const_mul _), integral_const_mul, integral_const, smul_eq_mul]
        ring
  have hA₂ : (fun ω => ∫ x, heatFlow (fun y => (y - c) ^ 2) s x ∂ν ω) =ᵐ[Q]
      fun ω => r₂ ω + s * mass ω := h₂i.mono fun ω hi => hH₂ ω hi
  have hA₄ : (fun ω => ∫ x, heatFlow (fun y => (y - c) ^ 4) s x ∂ν ω) =ᵐ[Q]
      fun ω => r₄ ω + 6 * s * r₂ ω + 3 * s ^ 2 * mass ω := by
    filter_upwards [hνi, h₂i] with ω hi hi₂
    exact hH₄ ω hi hi₂
  have hHeatI₂ : Integrable (fun ω => ∫ x, heatFlow (fun y => (y - c) ^ 2) s x ∂ν ω) Q :=
    (hr₂.add (hm₁.const_mul s)).congr hA₂.symm
  have hHeatI₄ : Integrable (fun ω => ∫ x, heatFlow (fun y => (y - c) ^ 4) s x ∂ν ω) Q :=
    ((hI.add (hr₂.const_mul (6 * s))).add (hm₁.const_mul (3 * s ^ 2))).congr hA₄.symm
  have hSpatial₂ : ∀ᵐ ω ∂Q, Integrable (heatFlow (fun y => (y - c) ^ 2) s) (ν ω) :=
    h₂i.mono fun ω hi => by
      letI : IsFiniteMeasure (ν ω) := ⟨(hν₁ ω).trans_lt ENNReal.one_lt_top⟩
      refine (hi.add (integrable_const s)).congr ?_
      exact ae_of_all _ fun x => (heatFlow_centered_sq c hs x).symm
  have hSpatial₄ : ∀ᵐ ω ∂Q, Integrable (heatFlow (fun y => (y - c) ^ 4) s) (ν ω) := by
    filter_upwards [hνi, h₂i] with ω hi hi₂
    letI : IsFiniteMeasure (ν ω) := ⟨(hν₁ ω).trans_lt ENNReal.one_lt_top⟩
    refine ((hi.add (hi₂.const_mul (6 * s))).add (integrable_const (3 * s ^ 2))).congr ?_
    exact ae_of_all _ fun x => by
      rw [heatFlow_centered_fourth c hs]
      simp only [Pi.add_apply]
      ring
  have hGauss (n : ℕ) (x : ℝ) :
      Integrable (fun z => (x + z - c) ^ n) (gaussianReal 0 s.toNNReal) := by
    simpa only [show ∀ z : ℝ, x + z - c = (x - c) + z from fun z => by ring] using
      integrable_gaussian_shift_pow (x - c) s.toNNReal n
  obtain ⟨_, _, hC₂⟩ := condExp_heat_measure_moment hm hν hμ hν₁ hμ₁ hs hTest
    (v := fun x => (x - c) ^ 2) (by fun_prop) (fun _ => sq_nonneg _) (hGauss 2) hSpatial₂ hHeatI₂
  obtain ⟨hi₄, hR₄, hC₄⟩ := condExp_heat_measure_moment hm hν hμ hν₁ hμ₁ hs hTest
    (v := fun x => (x - c) ^ 4) (by fun_prop) (fun _ => by positivity) (hGauss 4) hSpatial₄ hHeatI₄
  have hR₂ : MemLp R₂ 2 Q := (memLp_two_iff_integrable_sq (hMe hμ 2 (by decide)).aestronglyMeasurable).mpr (by
    apply hR₄.mono' ((hMe hμ 2 (by decide)).pow_const 2).aestronglyMeasurable
    filter_upwards [hi₄] with ω hi₄
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact spatial_centered_second_sq_le_fourth (hμ₁ ω) c hi₄)
  exact ⟨hR₂, hR₄, hi₄, hC₂.trans hA₂, hC₄.trans hA₄⟩

end SBM
