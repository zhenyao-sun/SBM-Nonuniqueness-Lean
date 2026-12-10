import SBM.FrozenConditionalLaplace

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {F : Filtration ℝ mΩ}

/-- A linear combination with a bounded initial multiplier preserves
the exact compensated square of two martingales. -/
theorem martingale_initial_weight_pair_compensated
    (M N A B C : ℝ → Ω → ℝ)
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hB : Martingale (fun t ω => N t ω ^ 2 - B t ω) F P)
    (hC : Martingale (fun t ω => M t ω * N t ω - C t ω) F P)
    {c : Ω → ℝ} {D : ℝ} (hc : ∀ t, StronglyMeasurable[F t] c) (hD : ∀ ω, |c ω| ≤ D) :
    let S (t : ℝ) (ω : Ω) := M t ω + c ω * N t ω
    let V (t : ℝ) (ω : Ω) := A t ω + 2 * c ω * C t ω + c ω ^ 2 * B t ω
    Martingale S F P ∧ Martingale (fun t ω => S t ω ^ 2 - V t ω) F P := by
  intro S V
  have hS : Martingale S F P := hM.add
    (martingale_mul_initial_weight hN hc (fun ω => (Real.norm_eq_abs _).trans_le (hD ω)))
  have hNewC := martingale_mul_initial_weight hC (c := fun ω => 2 * c ω)
    (D := 2 * D) (fun t => (hc t).const_mul 2) (fun ω => by
      rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hD ω) (by norm_num))
  have hNewB := martingale_mul_initial_weight hB (c := fun ω => c ω ^ 2)
    (D := D ^ 2) (fun t => by
      letI : MeasurableSpace Ω := F t
      exact ((hc t).measurable.pow_const 2).stronglyMeasurable) (fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (c ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD ω) 2)
  refine ⟨hS, ?_⟩
  convert (hA.add hNewC).add hNewB using 1
  funext t ω
  simp only [S, V, Pi.add_apply]
  ring

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
/-- The exact conditional scalar Laplace identity for two continuous
tests with a random multiplier known at the initial time. -/
theorem expected_pair_exp_neg_of_initial_event
    {T K₀ D : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K₀)
    {S : Set Ω} (hS : P S ≠ 0) (hSm : ∀ t, MeasurableSet[F t] S)
    (hStart : ∀ t, F 0 ≤ F t)
    (c : Ω → ℝ) (hc : ∀ t, StronglyMeasurable[F t] c) (hcB : ∀ ω, |c ω| ≤ D)
    (X Y M N A B C E b α β γ : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hY : Adapted F Y) (hE : Adapted F E)
    (hM : Martingale M F P) (hN : Martingale N F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hB : Martingale (fun t ω => N t ω ^ 2 - B t ω) F P)
    (hC : Martingale (fun t ω => M t ω * N t ω - C t ω) F P)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hMc : ∀ ω, Continuous (fun t => M t ω)) (hNc : ∀ ω, Continuous (fun t => N t ω))
    (hAc : ∀ ω, Continuous (fun t => A t ω)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hCc : ∀ ω, Continuous (fun t => C t ω)) (hEc : ∀ ω, Continuous (fun t => E t ω))
    (hM₀ : ∀ ω, M 0 ω = 0 ∧ N 0 ω = 0)
    (hbm : Measurable (uncurry b)) (hαm : Measurable (uncurry α))
    (hβm : Measurable (uncurry β)) (hγm : Measurable (uncurry γ))
    (hbi : Integrable (fun w : Ω × ℝ => b w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hαi : Integrable (fun w : Ω × ℝ => α w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hβi : Integrable (fun w : Ω × ℝ => β w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hγi : Integrable (fun w : Ω × ℝ => γ w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hPath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω + (∫ r in Ioc 0 t, b r ω) ∧ Y t ω = Y 0 ω + N t ω ∧
      A t ω = (∫ r in Ioc 0 t, α r ω) ∧ B t ω = (∫ r in Ioc 0 t, β r ω) ∧
      C t ω = ∫ r in Ioc 0 t, γ r ω) :
    let Z (t : ℝ) (ω : Ω) := X t ω + c ω * Y t ω
    let v (t : ℝ) (ω : Ω) := α t ω + 2 * c ω * γ t ω + c ω ^ 2 * β t ω
    (∀ᵐ ω ∂P[|S], |Z 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀) →
    (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E r ω ∧ v r ω ∈ Icc 0 (E r ω)) →
    (∀ t ∈ Icc 0 T, 0 ≤ᵐ[P[|S]] Z t) →
    (∫ ω, Real.exp (-Z T ω) ∂P[|S]) = (∫ ω, Real.exp (-Z 0 ω) ∂P[|S]) +
      ∫ t in Ioc 0 T, ∫ ω, Real.exp (-Z t ω) * (v t ω / 2 - b t ω) ∂P[|S] := by
  intro Z v hInit hCap hPos
  let L (t : ℝ) (ω : Ω) := M t ω + c ω * N t ω
  let V (t : ℝ) (ω : Ω) := A t ω + 2 * c ω * C t ω + c ω ^ 2 * B t ω
  obtain ⟨hL, hV⟩ := martingale_initial_weight_pair_compensated M N A B C hM hN hA hB hC hc hcB
  have hZa : Adapted F Z := fun t => (hX t).add ((hc t).mul (hY t))
  have hZc (ω : Ω) : Continuous (fun t => Z t ω) :=
    (hXc ω).add (continuous_const.mul (hYc ω))
  have hLc (ω : Ω) : Continuous (fun t => L t ω) :=
    (hMc ω).add (continuous_const.mul (hNc ω))
  have hVc (ω : Ω) : Continuous (fun t => V t ω) :=
    ((hAc ω).add (continuous_const.mul (hCc ω))).add (continuous_const.mul (hBc ω))
  have hL₀ (ω : Ω) : L 0 ω = 0 := by simp [L, (hM₀ ω).1, (hM₀ ω).2]
  have hcm : Measurable c := (hc 0).measurable.mono (F.le 0) le_rfl
  have h2c : Measurable (fun ω => 2 * c ω) := hcm.const_mul _
  have hsqc : Measurable (fun ω => c ω ^ 2) := hcm.pow_const 2
  have hvm : Measurable (uncurry v) :=
    (hαm.add ((h2c.comp measurable_snd).mul hγm)).add ((hsqc.comp measurable_snd).mul hβm)
  have hvi : Integrable (fun w : Ω × ℝ => v w.2 w.1) (P.prod (volume.restrict (Ioc 0 T))) := by
    have hγ' := hγi.bdd_mul' (h2c.comp measurable_fst).aestronglyMeasurable (c := 2 * D)
      (ae_of_all _ fun w => by
        change ‖2 * c w.1‖ ≤ _
        rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hcB w.1) (by norm_num))
    have hβ' := hβi.bdd_mul' (hsqc.comp measurable_fst).aestronglyMeasurable (c := D ^ 2)
      (ae_of_all _ fun w => by
        change ‖c w.1 ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (c w.1)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcB w.1) 2)
    exact (hαi.add hγ').add hβ'
  have hPath' : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      Z t ω = Z 0 ω + L t ω + (∫ s in Ioc 0 t, b s ω) ∧ V t ω = ∫ s in Ioc 0 t, v s ω := by
    filter_upwards [hPath, hαi.prod_right_ae, hβi.prod_right_ae, hγi.prod_right_ae] with ω he hα hβ hγ
    intro t ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := he t ht
    have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hα' := hα.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hβ' := (hβ.mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul (c ω ^ 2)
    have hγ' := (hγ.mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul (2 * c ω)
    refine ⟨?_, ?_⟩
    · simp only [Z, L, h1, h2, mul_add]
      ring
    · simp only [V, v]
      have hSum := integral_add (hα'.add hγ') hβ'
      have hPart := integral_add hα' hγ'
      simp only [Pi.add_apply] at hSum hPart
      rw [hSum, hPart, integral_const_mul, integral_const_mul, h3, h4, h5]
  exact expected_exp_neg_of_initial_event hT hK hS hSm hStart Z L V E b v hZa hE hL hV hZc hLc hVc hEc
    hL₀ hInit hbm hvm hbi hvi hCap hPath' hPos

end SBM
