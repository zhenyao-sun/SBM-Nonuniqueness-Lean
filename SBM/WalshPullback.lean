import SBM.WalshMartingale

open MeasureTheory Set Filter

namespace SBM

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
variable {F : StochasticBasis Ω P} {F' : StochasticBasis Ξ Q}

private def sampleMap (ψ : Ξ → Ω) (p : Ξ × SpaceTime) : Ω × SpaceTime := (ψ p.1, p.2)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem StochasticBasis.measurable_predictableSample {ψ : Ξ → Ω}
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ) :
    Measurable[F'.predictable, F.predictable] (sampleMap ψ) := by
  refine @measurable_generateFrom _ _ F'.predictable _ _ ?_
  intro A hA
  rcases hA with ⟨r, B, hB, rfl⟩ | ⟨B, C, hB, hC, rfl⟩
  · exact MeasurableSpace.GenerateMeasurable.basic _
      (Or.inl ⟨r, ψ ⁻¹' B, hF r.start r.nonneg_start hB, rfl⟩)
  · exact MeasurableSpace.GenerateMeasurable.basic _
      (Or.inr ⟨ψ ⁻¹' B, C, hF 0 le_rfl hB, hC, rfl⟩)

/-- Pull back a predictable integrand along a measure-preserving map
that respects the filtrations at nonnegative times. -/
noncomputable def PredictableL2.pullback (g : PredictableL2 F) {ψ : Ξ → Ω}
    (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ) : PredictableL2 F' where
  val := g.val ∘ sampleMap ψ
  predictable := g.predictable.comp (StochasticBasis.measurable_predictableSample hF)
  squareIntegrable := g.squareIntegrable.comp_measurePreserving
    (hψ.prod (MeasurePreserving.id intensity))

set_option maxHeartbeats 650000 in
/-- A measure-preserving map that respects the filtration and rectangle
noise also transports the integral of every predictable L² integrand. -/
theorem WhiteNoise.walshIntegral_pullback_ae_eq (W : WhiteNoise F) (W' : WhiteNoise F')
    {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hvalue : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ) (g : PredictableL2 F) :
    (W'.walshIntegral.integral (g.pullback hψ hF) : Ξ → ℝ)
      =ᵐ[Q] fun p => W.walshIntegral.integral g (ψ p) := by
  let hprod := hψ.prod (MeasurePreserving.id intensity)
  let A : Lp ℝ 2 (noiseProductMeasure P) →L[ℝ] Lp ℝ 2 (noiseProductMeasure Q) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (sampleMap ψ) hprod).toContinuousLinearMap
  let B : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 Q :=
    (Lp.compMeasurePreservingₗᵢ ℝ ψ hψ).toContinuousLinearMap
  let K : (Lp ℝ 2 (noiseProductMeasure P) × Lp ℝ 2 P) →L[ℝ]
      (Lp ℝ 2 (noiseProductMeasure Q) × Lp ℝ 2 Q) :=
    (A.comp (ContinuousLinearMap.fst ℝ _ _)).prod (B.comp (ContinuousLinearMap.snd ℝ _ _))
  have hA (u : PredictableL2 F) :
      A (u.squareIntegrable.toLp u.val) =
        (u.pullback hψ hF).squareIntegrable.toLp (u.pullback hψ hF).val := rfl
  have hB (x : Lp ℝ 2 P) : (B x : Ξ → ℝ) =ᵐ[Q] fun p => x (ψ p) :=
    Lp.coeFn_compMeasurePreserving x hψ
  have helem (r : Rectangle) (S : Set Ω) (hS : MeasurableSet[F.filtration r.start] S)
      (x : W.walshOperator.domain)
      (hx : x.val = (PredictableL2.elementary r S hS).squareIntegrable.toLp
        (PredictableL2.elementary r S hS).val) :
      K (x.val, W.walshOperator x) ∈ W'.walshOperator.graph := by
    let u : PredictableL2 F := PredictableL2.elementary r S hS
    let S' : Set Ξ := ψ ⁻¹' S
    have hS' : MeasurableSet[F'.filtration r.start] S' := hF r.start r.nonneg_start hS
    let u' := u.pullback hψ hF
    have hu' : u'.val =ᵐ[noiseProductMeasure Q] (S' ×ˢ r.region).indicator (fun _ => 1) := by
      refine ae_of_all _ fun p => ?_
      change (S ×ˢ r.region).indicator (fun _ => 1) (ψ p.1, p.2) =
        (S' ×ˢ r.region).indicator (fun _ => 1) p
      rfl
    have hxI : W.walshOperator x = W.walshIntegral.integral u := by
      apply W.eq_walshIntegral_of_graph_mem u
      rw [← hx]
      exact W.walshOperator.mem_graph x
    have hI := W.walshIntegral.elementary r S u hS (ae_of_all _ fun _ => rfl)
    have hI' := W'.walshIntegral.elementary r S' u' hS' hu'
    have he : (B (W.walshIntegral.integral u) : Ξ → ℝ) =ᵐ[Q]
        W'.walshIntegral.integral u' := by
      refine (hB _).trans ((hI.comp_tendsto
        hψ.quasiMeasurePreserving.tendsto_ae).trans ?_)
      filter_upwards [hI', hvalue r] with p hp hval
      change (S.indicator (W.value r)) (ψ p) = W'.walshIntegral.integral u' p
      rw [hp]
      by_cases h : ψ p ∈ S
      · simp [S', h, hval]
      · simp [S', h]
    have hPair : K (x.val, W.walshOperator x) =
        (u'.squareIntegrable.toLp u'.val, W'.walshIntegral.integral u') := by
      rw [hx, hxI]
      exact Prod.ext (hA u) (Lp.ext he)
    rw [hPair]
    exact W'.walshIntegral_graph_mem u'
  have hG := W.walshIntegral_graph_mem g
  obtain ⟨x, hx₁, hx₂⟩ := (LinearPMap.mem_graph_iff _).mp hG
  change x.val = g.squareIntegrable.toLp g.val at hx₁
  change W.walshOperator x = W.walshIntegral.integral g at hx₂
  have hgraph : K (g.squareIntegrable.toLp g.val, W.walshIntegral.integral g) ∈ W'.walshOperator.graph := by
    rw [← hx₁, ← hx₂]
    exact W.walsh_graph_mem_of_elementary_into W' K helem x
  have h' := W'.eq_walshIntegral_of_graph_mem (g.pullback hψ hF) _ (by
    rw [← hA g]
    exact hgraph)
  change B (W.walshIntegral.integral g) = _ at h'
  rw [← h']
  exact hB _


/-- The filtered pullback also commutes with deterministic time truncation
of the Walsh process. -/
theorem WhiteNoise.walshProcess_pullback_ae_eq (W : WhiteNoise F) (W' : WhiteNoise F')
    {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hvalue : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ) (g : PredictableL2 F) (t : ℝ) :
    W'.walshProcess (g.pullback hψ hF) t =ᵐ[Q] W.walshProcess g t ∘ ψ := by
  have hcut : (g.pullback hψ hF).restrictTime t = (g.restrictTime t).pullback hψ hF := by
    rfl
  exact (W'.walshProcess_ae_eq _ t).trans (hcut ▸
    ((W.walshIntegral_pullback_ae_eq W' hψ hF hvalue (g.restrictTime t)).trans
      ((W.walshProcess_ae_eq g t).symm.comp_tendsto hψ.quasiMeasurePreserving.tendsto_ae)))

end SBM
