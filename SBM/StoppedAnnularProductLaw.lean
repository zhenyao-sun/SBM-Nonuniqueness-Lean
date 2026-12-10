import SBM.ResponseSpatialRateBound

open Filter MeasureTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
variable [IsProbabilityMeasure Q]

/-- Spatially nonnegative fields with integrable mean mass can be
handled under the joint sample-space and Lebesgue measure. -/
theorem integrable_product_of_spatial_mass
    {D : Ω × ℝ → ℝ} (hD : Measurable D)
    (hDInt : ∀ᵐ ω ∂Q, Integrable (fun x => D (ω, x)))
    (hD₀ : ∀ᵐ ω ∂Q, ∀ᵐ x ∂volume, 0 ≤ D (ω, x))
    {H : Ω → ℝ} (hH : Integrable H Q)
    (hBound : ∀ᵐ ω ∂Q, (∫ x, D (ω, x)) ≤ H ω) :
    Integrable D (Q.prod volume) ∧
      (∀ᵐ p ∂Q.prod volume, 0 ≤ D p) ∧
      (∫ p, D p ∂Q.prod volume) ≤ ∫ ω, H ω ∂Q := by
  have hPos := (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hD)).2 hD₀
  have hNorm : Integrable (fun ω => ∫ x, ‖D (ω, x)‖) Q := by
    apply hH.mono' hD.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hD₀, hBound] with ω hp hb
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      integral_congr_ae (hp.mono fun _ hx => Real.norm_of_nonneg hx)]
    exact hb
  have hi := (integrable_prod_iff hD.aestronglyMeasurable).2 ⟨hDInt, hNorm⟩
  refine ⟨hi, hPos, ?_⟩
  rw [integral_prod _ hi]
  exact integral_mono_ae hi.integral_prod_left hH hBound

/-- Annular drift under the selected law with a lower bound on the
active gap mass and a mean spatial tail for its normalized density. -/
theorem stopped_annular_cross_le
    {D Z j σ : Ω → ℝ → ℝ} {M H : Ω → ℝ} {A : Set Ω}
    (hA : MeasurableSet A)
    (hDm : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hZm : Measurable (fun p : Ω × ℝ => Z p.1 p.2))
    (hjm : Measurable (fun p : Ω × ℝ => j p.1 p.2))
    (hσm : Measurable (fun p : Ω × ℝ => σ p.1 p.2)) (hM : Measurable M)
    {q L B : ℝ} (hq : 0 < q)
    (hH : Integrable H Q) (hH₀ : 0 ≤ᵐ[Q] H) (hHmean : (∫ ω, H ω ∂Q) ≤ L)
    (hData : ∀ᵐ ω ∂Q, ω ∈ A →
        Integrable (D ω) ∧ (∫ x, D ω x) = H ω ∧ q ≤ M ω ∧
        ∀ᵐ x ∂volume, 0 ≤ D ω x ∧ σ ω x ^ 2 ≤ 2 * D ω x ∧ j ω x ^ 2 ≤ Z ω x)
    (hGap : ∀ᵐ ω ∂Q, Integrable (Z ω) ∧ (∫ x, Z ω x) = M ω ∧ 0 < M ω ∧
      ∀ᵐ x ∂volume, 0 ≤ Z ω x)
    {y ψ : Ω × ℝ → ℝ} (hy : Measurable y) (hψ : Measurable ψ)
    (hψ₀ : ∀ p, 0 ≤ ψ p) (hψ₁ : ∀ p, ψ p ≤ 1)
    {R e : ℝ} (he : 0 ≤ e)
    (hTail : (∫ ω, ∫ x in {x | R < |y (ω, x)|}, Z ω x / M ω ∂volume ∂Q) ≤ B)
    (hψe : ∀ p, |y p| ≤ R → ψ p ≤ e) :
    let J (ω : Ω) := A.indicator (fun ω => (∫ x, ψ (ω, x) * (j ω x * σ ω x)) / M ω) ω
    Integrable J Q ∧ (∫ ω, J ω ∂Q) ≤
      (Real.sqrt 2 / Real.sqrt q) * Real.sqrt L * (Real.sqrt B + e) := by
  classical
  intro J
  let μ := Q.prod (volume : Measure ℝ)
  let A' : Set (Ω × ℝ) := Prod.fst ⁻¹' A
  let D' := A'.indicator (fun p : Ω × ℝ => D p.1 p.2)
  let ρ (p : Ω × ℝ) := Z p.1 p.2 / M p.1
  let F := A'.indicator (fun p : Ω × ℝ => j p.1 p.2 * σ p.1 p.2 / M p.1)
  let U := {p : Ω × ℝ | R < |y p|}
  have hA' : MeasurableSet A' := measurable_fst hA
  have hD'm : Measurable D' := hDm.indicator hA'
  have hρm : Measurable ρ := hZm.div (hM.comp measurable_fst)
  have hFm : Measurable F := ((hjm.mul hσm).div (hM.comp measurable_fst)).indicator hA'
  have hU : MeasurableSet U := measurableSet_lt measurable_const hy.abs
  have hD' : ∀ᵐ ω ∂Q, Integrable (fun x => D' (ω, x)) ∧
      (∀ᵐ x ∂volume, 0 ≤ D' (ω, x)) ∧ (∫ x, D' (ω, x)) ≤ H ω := by
    filter_upwards [hData, hH₀] with ω hd hHω
    by_cases h : ω ∈ A
    · obtain ⟨hDi, hMass, _, hPos⟩ := hd h
      have he : (fun x => D' (ω, x)) = D ω :=
        funext fun x => indicator_of_mem (show (ω, x) ∈ A' from h) _
      simp only [he, hMass]
      exact ⟨hDi, hPos.mono (fun x hx => (congrFun he x).symm ▸ hx.1), le_rfl⟩
    · have he : (fun x => D' (ω, x)) = 0 :=
        funext fun x => indicator_of_notMem (show (ω, x) ∉ A' from h) _
      refine ⟨?_, ?_, ?_⟩
      · rw [he]
        exact integrable_zero _ _ _
      · exact ae_of_all _ fun x => (congrFun he x).symm ▸ le_rfl
      · rw [he]
        change (∫ _ : ℝ, (0 : ℝ)) ≤ H ω
        simpa only [integral_zero] using hHω
  have hρ : ∀ᵐ ω ∂Q, Integrable (fun x => ρ (ω, x)) ∧
      (∀ᵐ x ∂volume, 0 ≤ ρ (ω, x)) ∧ (∫ x, ρ (ω, x)) = 1 := by
    filter_upwards [hGap] with ω h
    refine ⟨h.1.div_const (M ω), h.2.2.2.mono (fun _ h' => div_nonneg h' h.2.2.1.le), ?_⟩
    simp only [ρ, integral_div, h.2.1, div_self h.2.2.1.ne']
  obtain ⟨hDi, hD₀, hDL⟩ := integrable_product_of_spatial_mass hD'm
    (hD'.mono fun _ h => h.1) (hD'.mono fun _ h => h.2.1) hH (hD'.mono fun _ h => h.2.2)
  obtain ⟨hρi, hρ₀, hρL⟩ := integrable_product_of_spatial_mass hρm
    (hρ.mono fun _ h => h.1) (hρ.mono fun _ h => h.2.1) (integrable_const (1 : ℝ))
    (hρ.mono fun _ h => h.2.2.le)
  have hρL' : (∫ p, ρ p ∂μ) ≤ 1 := by simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hρL
  let K := Real.sqrt 2 / Real.sqrt q
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hPoint : ∀ᵐ p ∂μ, |F p| ≤ K * (Real.sqrt (D' p) * Real.sqrt (ρ p)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hFm.abs
      (measurable_const.mul ((Real.continuous_sqrt.measurable.comp hD'm).mul
        (Real.continuous_sqrt.measurable.comp hρm))))).2
    filter_upwards [hData, hGap] with ω hw hz
    by_cases h : ω ∈ A
    · obtain ⟨_, _, hM, hb⟩ := hw h
      filter_upwards [hb, hz.2.2.2] with x hx hz
      change |F (ω, x)| ≤ K * (Real.sqrt (D' (ω, x)) * Real.sqrt (ρ (ω, x)))
      unfold F D'
      rw [indicator_of_mem (show (ω, x) ∈ A' from h),
        indicator_of_mem (show (ω, x) ∈ A' from h)]
      simpa only [K, ρ, mul_comm (j ω x) (σ ω x)] using
        SelectionAnnularMass.stopped_drift_pointwise hz hq hM hx.2.1 hx.2.2
    · exact ae_of_all _ fun x => by
        change |F (ω, x)| ≤ K * (Real.sqrt (D' (ω, x)) * Real.sqrt (ρ (ω, x)))
        unfold F D'
        rw [indicator_of_notMem (show (ω, x) ∉ A' from h),
          indicator_of_notMem (show (ω, x) ∉ A' from h)]
        simp
  have hFi := (SelectionAnnularMass.stopped_drift_on_set_le hDi hρi hD₀ hρ₀ (B := univ) hK
    (by simpa only [Measure.restrict_univ] using hFm.aestronglyMeasurable)
    (by simpa only [Measure.restrict_univ] using hPoint)).1
  rw [Measure.restrict_univ] at hFi
  have hψB (p : Ω × ℝ) : ‖ψ p‖ ≤ 1 := by rw [Real.norm_of_nonneg (hψ₀ p)]; exact hψ₁ p
  have hWI : Integrable (fun p => ψ p * F p) μ := hFi.bdd_mul hψ.aestronglyMeasurable ⟨1, hψB⟩
  have hAi : Integrable (fun p => |F p| * ψ p) μ := by
    simpa only [mul_comm] using hFi.abs.bdd_mul hψ.aestronglyMeasurable ⟨1, hψB⟩
  have hT : (∫ p in U, ρ p ∂μ) ≤ B := by
    rw [← integral_indicator hU, integral_prod _ (hρi.indicator hU)]
    refine (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))).trans hTail
    have hMeasY : MeasurableSet {x | R < |y (ω, x)|} :=
      measurableSet_lt measurable_const (hy.comp (measurable_const.prodMk measurable_id)).abs
    rw [← integral_indicator hMeasY]
    rfl
  have hEq : J =ᵐ[Q] fun ω => ∫ x, ψ (ω, x) * F (ω, x) := ae_of_all _ fun ω => by
    by_cases h : ω ∈ A
    · rw [show J ω = A.indicator _ ω from rfl, indicator_of_mem h, ← integral_div]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change ψ (ω, x) * (j ω x * σ ω x) / M ω = ψ (ω, x) * F (ω, x)
        unfold F
        rw [indicator_of_mem (show (ω, x) ∈ A' from h), mul_div_assoc]
    · have he : ∀ x, F (ω, x) = 0 :=
        fun _ => indicator_of_notMem (show (ω, _) ∉ A' from h) _
      simp [J, h, he]
  refine ⟨hWI.integral_prod_left.congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, ← integral_prod _ hWI]
  exact (integral_mono hWI hAi (fun p => by
    rw [mul_comm (ψ p) (F p)]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hψ₀ p))).trans
      (SelectionAnnularMass.annular_drift_le hDi hρi hD₀ hρ₀ hFm.aestronglyMeasurable hK he hPoint
        (hDL.trans hHmean) hρL' hU hT (ae_of_all _ hψ₀) hψ₁
        (fun p hp => hψe p (le_of_not_gt hp)))

end SBM
