import SBM.LocalReplayPullback
import SBM.CanonicalNoiseRealization
import SBM.ShiftedSourceCoordinate

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

/-- For fixed interval and bump data, one canonical stopped replay
represents every local tent replay driven by the supplied noise.
Both the stopping time and every fixed-site evaluation are represented. -/
theorem exists_canonical_local_replay_representation {η s m : ℝ} (hη : 0 < η)
    (hs : 0 ≤ s) (hm : 0 < m) (D a : ℝ) {w : ℝ → ℝ}
    (hw : Measurable w) (hL : MemLp w 2 volume) (hwi : Integrable w)
    {R : ℝ} (hR : 0 ≤ R) (hwb : ∀ y, |w y| ≤ R) :
    ∃ (τ : GaussianNoiseSample → ℝ) (v : Field GaussianNoiseSample),
      Measurable τ ∧
      Measurable[gaussianNoiseBasis.predictable]
        (fun z : GaussianNoiseSample × SpaceTime => v z.1 z.2.1 z.2.2) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : StochasticBasis Ω P} (W : WhiteNoise F) {B : ℝ → Ω → ℝ},
        let d : BoundedPredictableField F := BoundedPredictableField.freeHeat tent
          continuous_tent.measurable (R := 1) (fun y => by
            rw [abs_of_nonneg (tent_nonneg y)]
            exact tent_le_one y)
        let g : PredictableL2 F := PredictableL2.ofSpatialWeight hs
          (le_add_of_nonneg_right hm.le) hw hL
        (∀ ω, Continuous (fun t => B t ω)) →
        (∀ t, B t =ᵐ[P] W.walshProcess g t) →
        ∀ V : LocalReplay W η s m D a w d B,
          (V.stopping =ᵐ[P] τ ∘ W.canonicalSample) ∧
            ∀ t > 0, t ≤ s + m → ∀ x,
              (fun ω => V.field ω t x) =ᵐ[P] fun ω => v (W.canonicalSample ω) t x := by
  have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
  have htbound (y : ℝ) : |tent y| ≤ 1 := by
    rw [abs_of_nonneg (tent_nonneg y)]
    exact tent_le_one y
  let d : BoundedPredictableField gaussianNoiseBasis :=
    BoundedPredictableField.freeHeat tent continuous_tent.measurable htbound
  let g : PredictableL2 gaussianNoiseBasis := PredictableL2.ofSpatialWeight hs hsT hw hL
  obtain ⟨B, hBm, hBe, hBc⟩ := canonicalWhiteNoise.exists_continuous_walshProcess g
  obtain ⟨U⟩ := LocalReplay.exists_of_coordinate (W := canonicalWhiteNoise) hη hs hm D a d hw hwi hR hwb B hBm hBc
  have hτm : Measurable U.stopping := measurable_of_Iic fun r =>
    gaussianNoiseBasis.filtration.le r _ (U.stoppingTime r)
  refine ⟨U.stopping, U.field, hτm, U.field_predictable, ?_⟩
  intro Ω _ P _ F W C d' g' hCc hCe V
  let ψ := W.canonicalSample
  have hψ := W.measurePreserving_canonicalSample
  have hF : ∀ t ≥ 0, Measurable[F.filtration t, gaussianNoiseBasis.filtration t] ψ :=
    fun _ ht => W.measurable_canonicalSample_filtration ht
  have hval (r : Rectangle) : W.value r =ᵐ[P] canonicalWhiteNoise.value r ∘ ψ := ae_eq_refl _
  have hg : g.pullback hψ hF = g' := rfl
  let U' := U.pullback hs hψ hF hval (d' := d') rfl
  have hBg (t : ℝ) : (fun ω => B t (ψ ω)) =ᵐ[P] W.walshProcess g' t := by
    have h := canonicalWhiteNoise.walshProcess_pullback_ae_eq W hψ hF hval g t
    rw [hg] at h
    exact ((hBe t).comp_tendsto hψ.quasiMeasurePreserving.tendsto_ae).trans h.symm
  have hBc' : ∀ᵐ ω ∂P, ContinuousOn (fun t => B t (ψ ω)) (Icc s (s + m)) :=
    ae_of_all _ fun ω => (hBc (ψ ω)).continuousOn
  have hCc' : ∀ᵐ ω ∂P, ContinuousOn (fun t => C t ω) (Icc s (s + m)) :=
    ae_of_all _ fun ω => (hCc ω).continuousOn
  have hsame := ae_eqOn_Icc_of_continuousOn hCc' hBc'
    (fun t _ => (hCe t).trans (hBg t).symm)
  exact V.ae_eq hη hs hm hR hwb U' hsame

end SBM
