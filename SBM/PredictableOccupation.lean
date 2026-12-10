import SBM.PredictableHistory
import SBM.PredictableDuhamel

open MeasureTheory Set Function Filter

namespace SBM

/-- A regularized predictable field with locally bounded pointwise
second moments has an adapted, pathwise interval-integrable version
of its spatial occupation rate against an integrable weight. -/
theorem StochasticBasis.exists_randomWeight_occupationRate
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : StochasticBasis Ω P) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ}
    (hU : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧
      (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    {η : ℝ} (hη : 0 < η) {w : Ω → ℝ → ℝ}
    (hw : Measurable[(F.filtration s).prod inferInstance] (uncurry w))
    {g : ℝ → ℝ} (hgi : Integrable g) (hgw : ∀ ω y, |w ω y| ≤ |g y|) :
    ∃ G : Ω → ℝ → ℝ,
      (∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, w ω y * regularizedCoeff η (u ω r y)) ∧
      (∀ t ∈ Icc s T, Measurable[F.filtration t] (fun ω => ∫ r in s..t, G ω r)) ∧
      ∀ ω, IntervalIntegrable (G ω) volume s T := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc s T)
  letI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let ν : Measure SpaceTime := μ.prod volume
  let H (z : Ω × SpaceTime) : ℝ := w z.1 z.2.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)
  let K : ℝ := (2 * Real.sqrt η)⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have hσ : Measurable (regularizedCoeff η) := by unfold regularizedCoeff; fun_prop
  have hHm : Measurable H :=
    ((hw.mono (sup_le_sup (MeasurableSpace.comap_mono (F.filtration.le s)) le_rfl) le_rfl).comp
      (measurable_fst.prodMk measurable_snd.snd)).mul (hσ.comp (hu.mono F.predictable_le le_rfl))
  have hcoef (z : ℝ) : |regularizedCoeff η z| ≤ K * (1 + z ^ 2) := by
    have h0 : regularizedCoeff η 0 = 0 := by simp [regularizedCoeff]
    have h := abs_regularizedCoeff_sub_le hη z 0
    rw [h0, sub_zero, sub_zero, div_eq_mul_inv, mul_comm |z|] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|z| - 1), sq_abs z]) hK)
  have hsec (p : SpaceTime) (hp : p.1 ∈ Ioc s T) :
      Integrable (fun ω => H (ω, p)) P ∧
      (∫ ω, ‖H (ω, p)‖ ∂P) ≤ |g p.2| * K * (1 + M) := by
    let A (ω : Ω) := (|g p.2| * K) * (1 + u ω p.1 p.2 ^ 2)
    have hA : Integrable A P :=
      ((integrable_const (1 : ℝ)).add (hU p hp.2).1).const_mul _
    have hle (ω : Ω) : ‖H (ω, p)‖ ≤ A ω := by
      simp only [H, A, Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul (hgw ω p.2) (hcoef (u ω p.1 p.2)) (abs_nonneg _) (abs_nonneg _)
    have hi : Integrable (fun ω => H (ω, p)) P :=
      hA.mono' (hHm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall hle)
    refine ⟨hi, (integral_mono hi.norm hA hle).trans ?_⟩
    rw [show (∫ ω, A ω ∂P) = (|g p.2| * K) * (∫ ω, (1 + u ω p.1 p.2 ^ 2) ∂P) from
      integral_const_mul _ _, integral_add (integrable_const _) (hU p hp.2).1]
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      mul_le_mul_of_nonneg_left (add_le_add_left (hU p hp.2).2 1) (mul_nonneg (abs_nonneg _) hK)
  have hp : ∀ᵐ p ∂ν, p.1 ∈ Ioc s T := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Eventually.of_forall fun _ => hr
  have hJ : Integrable H (P.prod ν) := by
    refine (integrable_prod_iff' hHm.aestronglyMeasurable).mpr ⟨hp.mono fun p h => (hsec p h).1, ?_⟩
    have hB : Integrable (fun p : SpaceTime => |g p.2| * K * (1 + M)) ν :=
      ((hgi.abs.comp_snd μ).mul_const K).mul_const _
    apply hB.mono' (hHm.norm.comp measurable_swap).aestronglyMeasurable.integral_prod_right'
    filter_upwards [hp] with p hp
    change ‖∫ ω, ‖H (ω, p)‖ ∂P‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hsec p hp).2
  have hAssoc := (measurePreserving_prodAssoc P μ (volume : Measure ℝ)).integrable_comp_of_integrable hJ
  let R (ω : Ω) (r : ℝ) := ∫ y, w ω y * regularizedCoeff η (u ω r y)
  have hR : Integrable (uncurry R) (P.prod μ) := hAssoc.integral_prod_left
  have hRate : ∀ᵐ ω ∂P, IntervalIntegrable (R ω) volume s T := by
    filter_upwards [hR.prod_right_ae] with ω hω
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).2 hω
  let Bad : Set Ω := {ω | ¬ IntervalIntegrable (R ω) volume s T}
  have hbad₀ : P Bad = 0 := ae_iff.mp hRate
  have hbad : MeasurableSet[F.filtration 0] Bad := F.complete₀ Bad hbad₀
  let G (ω : Ω) (r : ℝ) := if ω ∈ Bad then 0 else R ω r
  refine ⟨G, hRate.mono (fun ω hω r => if_neg (show ω ∉ Bad from fun h => h hω)), ?_, ?_⟩
  · intro t ht
    have hBm : MeasurableSet[F.filtration t] Bad := F.filtration.mono (hs.trans ht.1) Bad hbad
    have hA := F.measurable_accumulatedRate_randomWeight (hs.trans ht.1) ht.1 u hu η hw
    letI : MeasurableSpace Ω := F.filtration t
    have h : Measurable (fun ω => if ω ∈ Bad then (0 : ℝ) else ∫ r in s..t, R ω r) :=
      Measurable.ite hBm measurable_const hA
    convert h using 1
    funext ω
    by_cases h' : ω ∈ Bad <;> simp [G, h']
  · intro ω
    by_cases h : ω ∈ Bad
    · simp [G, h]
    · have hi : IntervalIntegrable (R ω) volume s T := of_not_not h
      simpa [G, h] using hi


/-- Occupation rates for deterministic integrable spatial weights. -/
theorem StochasticBasis.exists_occupationRate
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : StochasticBasis Ω P) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ}
    (hU : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧
      (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    {η : ℝ} (hη : 0 < η) {w : ℝ → ℝ} (hw : Measurable w) (hwi : Integrable w) :
    ∃ G : Ω → ℝ → ℝ,
      (∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, w y * regularizedCoeff η (u ω r y)) ∧
      (∀ t ∈ Icc s T, Measurable[F.filtration t] (fun ω => ∫ r in s..t, G ω r)) ∧
      ∀ ω, IntervalIntegrable (G ω) volume s T :=
  F.exists_randomWeight_occupationRate hs hsT u hu hU hη (w := fun _ => w)
    (hw.comp measurable_snd) hwi (fun _ _ => le_rfl)

end SBM
