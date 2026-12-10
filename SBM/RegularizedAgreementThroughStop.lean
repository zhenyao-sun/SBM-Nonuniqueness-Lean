import SBM.RegularizedStoppedUniqueness

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem exists_bounded_stopRestriction {τ : Ω → ℝ}
    (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧
      (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) :
    ∃ U : BoundedPredictableField F, U.val = fun ω t x =>
      if t ∈ Ioc 0 T then stopControl τ u ω t x else 0 := by
  let V : Field Ω := fun ω t x => if t ∈ Ioc 0 T then stopControl τ u ω t x else 0
  have hVm : Measurable[F.predictable] (fun z : Ω × SpaceTime => V z.1 z.2.1 z.2.2) := by
    have hcut : MeasurableSet[F.predictable] {z : Ω × SpaceTime | z.2.1 ∈ Ioc 0 T} := by
      convert F.predictable_timeCut T using 1
      ext z
      simp [timeCut]
    exact Measurable.ite hcut (F.predictable_stopControl hτ hτ₀ u hu) measurable_const
  have hM₀ : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (hM (0, 0) hT).2
  have hB (p : SpaceTime) : Integrable (fun ω => V ω p.1 p.2 ^ 2) P ∧
      (∫ ω, V ω p.1 p.2 ^ 2 ∂P) ≤ M := by
    by_cases hp : p.1 ∈ Ioc 0 T
    · have hm : Measurable (fun ω => V ω p.1 p.2 ^ 2) :=
        (((hVm.mono F.predictable_le le_rfl).comp (measurable_id.prodMk measurable_const)).pow_const 2)
      have hle (ω : Ω) : V ω p.1 p.2 ^ 2 ≤ u ω p.1 p.2 ^ 2 := by
        by_cases h : p.1 ≤ τ ω
        · simp only [V, stopControl, if_pos hp, if_pos h, le_refl]
        · simp only [V, stopControl, if_pos hp, if_neg h, zero_pow (by decide : 2 ≠ 0), sq_nonneg]
      have hvi := (hM p hp.2).1.mono' hm.aestronglyMeasurable (Eventually.of_forall
        fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
      exact ⟨hvi, (integral_mono hvi (hM p hp.2).1 hle).trans (hM p hp.2).2⟩
    · simp only [V, if_neg hp, zero_pow (by decide : 2 ≠ 0), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, hM₀⟩
  exact ⟨BoundedPredictableField.ofSquareBound V hVm (fun p => (hB p).1) (fun p => (hB p).2), rfl⟩

private theorem WhiteNoise.exists_bounded_stoppedMild (W : WhiteNoise F) {τ : Ω → ℝ}
    (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (η : ℝ) (d : BoundedPredictableField F) (b c u : Field Ω)
    (hbc : ∀ ω r y, r ≤ τ ω → b ω r y = c ω r y)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧
      (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (heq : ∀ t > 0, t ≤ T → ∀ x, ControlledMildAt W η d b u t x) :
    ∃ U : BoundedPredictableField F,
      U.val = (fun ω t x => if t ∈ Ioc 0 T then stopControl τ u ω t x else 0) ∧
      ∀ t > 0, t ≤ T → ∀ x, ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η U.val t x ∧
        ∀ᵐ ω ∂P, t ≤ τ ω → U.val ω t x = d.val ω t x + W.walshIntegral.integral g ω +
          driftConvolution (regularizedDriftSource η c U.val) ω t x := by
  obtain ⟨U, hU⟩ := exists_bounded_stopRestriction hτ hτ₀ u hu hT hM
  refine ⟨U, hU, fun t ht htT x => ?_⟩
  obtain ⟨g, hg, hEq⟩ := W.controlledMildAt_throughStoppingTime hτ hτ₀ η d b c u hbc t x (heq t ht htT x)
  have hsite (ω : Ω) {r : ℝ} (hr : r ∈ Ioc 0 T) (y : ℝ) :
      U.val ω r y = stopControl τ u ω r y := by simp only [hU, if_pos hr]
  have hg' : g.val = regularizedConvolutionIntegrand η U.val t x := by
    rw [hg]
    funext z
    by_cases hz : 0 < z.2.1 ∧ z.2.1 < t
    · rw [regularizedConvolutionIntegrand, regularizedConvolutionIntegrand,
        hsite _ ⟨hz.1, hz.2.le.trans htT⟩]
    · simp [regularizedConvolutionIntegrand, convolutionKernel, hz]
  have hd (ω : Ω) : driftConvolution (regularizedDriftSource η c U.val) ω t x =
      driftConvolution (regularizedDriftSource η c (stopControl τ u)) ω t x := by
    apply integral_congr_ae
    apply ae_of_all
    intro p
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · simp only [regularizedDriftSource, hsite ω ⟨hp.1, hp.2.le.trans htT⟩ p.2]
    · simp [convolutionKernel, hp]
  exact ⟨g, hg', hEq.mono fun ω hω hτt => by rw [hsite ω ⟨ht, htT⟩, hd]; exact hω hτt⟩

/-- The regularized mild fields agree through the stop at every fixed
site when their multipliers agree there. Only pointwise second-moment
bounds up to the terminal horizon are required. -/
theorem WhiteNoise.regularized_ae_agrees_throughStoppingTime (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F) (b c u v : Field Ω)
    (hbc : ∀ ω r y, r ≤ τ ω → b ω r y = c ω r y)
    (hcm : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hca : ∀ ω r y, |c ω r y| ≤ B)
    (hum : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hvm : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    {T M₁ M₂ : ℝ} (hT : 0 ≤ T)
    (hU : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧
      (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M₁)
    (hV : ∀ p : SpaceTime, p.1 ≤ T → Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧
      (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M₂)
    (hu : ∀ t > 0, t ≤ T → ∀ x, ControlledMildAt W η d b u t x)
    (hv : ∀ t > 0, t ≤ T → ∀ x, ControlledMildAt W η d c v t x) :
    ∀ t > 0, t ≤ T → ∀ x, ∀ᵐ ω ∂P, t ≤ τ ω → u ω t x = v ω t x := by
  obtain ⟨U, hUv, hUm⟩ := W.exists_bounded_stoppedMild hτ hτ₀ η d b c u hbc hum hT hU hu
  obtain ⟨V, hVv, hVm⟩ := W.exists_bounded_stoppedMild hτ hτ₀ η d c c v
    (fun _ _ _ _ => rfl) hvm hT hV hv
  have hinit (p : SpaceTime) (hp : p.1 ≤ 0) :
      (fun ω => U.val ω p.1 p.2) =ᵐ[P] fun ω => V.val ω p.1 p.2 := by
    exact Eventually.of_forall fun ω => by
      have hn : p.1 ∉ Ioc 0 T := fun h => h.1.not_ge hp
      simp only [hUv, hVv, if_neg hn]
  have hout (ω : Ω) (t x : ℝ) (ht : τ ω < t) : U.val ω t x = V.val ω t x := by
    by_cases h : t ∈ Ioc 0 T
    · simp only [hUv, hVv, if_pos h, stopControl, if_neg (not_le_of_gt ht)]
    · simp only [hUv, hVv, if_neg h]
  intro t ht htT x
  filter_upwards [W.stoppedControlled_ae_eq hη d c hcm hB hca U V τ hT hinit hout hUm hVm (t, x) htT]
    with ω hω hτt
  change U.val ω t x = V.val ω t x at hω
  simpa only [hUv, hVv, if_pos (show t ∈ Ioc 0 T from ⟨ht, htT⟩), stopControl, if_pos hτt] using hω

end SBM
