import SBM.CanonicalWhiteNoise

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private def WhiteNoise.rawSample (W : WhiteNoise F) (ω : Ω) : Rectangle → ℝ :=
  fun r => W.value r ω

/-- Record every rectangle of the original noise as a canonical sample. -/
def WhiteNoise.canonicalSample (W : WhiteNoise F) (ω : Ω) : GaussianNoiseSample :=
  W.rawSample ω

omit [IsProbabilityMeasure P] in
private theorem WhiteNoise.measurable_rawSample (W : WhiteNoise F) :
    Measurable W.rawSample :=
  measurable_pi_lambda _ (fun r => (W.adapted r).mono (F.filtration.le r.stop) le_rfl)

/-- The rectangle record has the canonical joint cylinder law. -/
theorem WhiteNoise.map_canonicalSample_raw (W : WhiteNoise F) :
    P.map W.rawSample = gaussianRectangleNoiseLaw := by
  classical
  apply IsProjectiveLimit.unique _ gaussianRectangleNoiseLaw_projectiveLimit
  intro J
  let f (ω : Ω) (r : J) := W.value r ω
  have hf : Measurable f :=
    measurable_pi_lambda _ (fun r => (W.adapted r).mono (F.filtration.le r.1.stop) le_rfl)
  rw [Measure.map_map J.measurable_restrict W.measurable_rawSample]
  change P.map f = gaussianRectangleFamily J
  letI : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  apply finite_real_law_ext
  intro a
  have ha : Measurable (fun z : J → ℝ => ∑ i, a i * z i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  rw [Measure.map_map ha hf]
  let e := (Fintype.equivFin J).symm
  have he (ω : Ω) : (∑ i : Fin (Fintype.card J), a (e i) * W.value (e i) ω) =
      ∑ i : J, a i * W.value i ω := e.sum_comp (fun i : J => a i * W.value i.1 ω)
  have hsum := W.gaussian (Fintype.card J) (fun i => (e i).1) (a ∘ e)
  simp only [Function.comp_apply] at hsum
  simp_rw [he] at hsum
  have hquad : (∑ i : Fin (Fintype.card J), ∑ j : Fin (Fintype.card J),
      a (e i) * a (e j) * rectangleCovariance (e i) (e j)) =
      ∑ i : J, ∑ j : J, a i * a j * rectangleCovariance i j := by
    calc
      _ = ∑ i : Fin (Fintype.card J), ∑ j : J, a (e i) * a j * rectangleCovariance (e i) j := by
        exact Finset.sum_congr rfl (fun i _ =>
          e.sum_comp (fun j : J => a (e i) * a j * rectangleCovariance (e i).1 j.1))
      _ = _ := e.sum_comp (fun i : J => ∑ j : J, a i * a j * rectangleCovariance i.1 j.1)
  rw [hquad] at hsum
  exact hsum.trans (by
    rw [gaussianRectangleFamily, map_rectangleGaussianLaw_sum]
    apply congrArg (fun R : ℝ => gaussianReal 0 R.toNNReal)
    have henergy := rectangleCovariance_quadratic_eq_integral
      (Fintype.card J) (fun i => (e i).1) (a ∘ e)
    simp only [Function.comp_apply] at henergy
    rw [← hquad, henergy]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    exact congrArg (fun r : ℝ => r ^ 2)
      (e.sum_comp (fun i : J => i.1.region.indicator (fun _ => a i) p)))

private theorem WhiteNoise.rawSample_tendsto_ae (W : WhiteNoise F) :
    Tendsto W.canonicalSample (ae P) (ae gaussianRectangleNoiseLaw) := by
  change Tendsto W.rawSample (ae P) (ae gaussianRectangleNoiseLaw)
  rw [← W.map_canonicalSample_raw]
  exact Measure.tendsto_ae_map W.measurable_rawSample.aemeasurable

omit [IsProbabilityMeasure P] in
private theorem WhiteNoise.measurable_rawSample_past (W : WhiteNoise F) (t : ℝ) :
    Measurable[F.filtration t, gaussianRectangleRawPast t] W.canonicalSample := by
  classical
  apply Measurable.of_comap_le
  change (⨆ I : Finset Rectangle, rectangleInformation
    (fun i : I.filter (fun r => r.stop ≤ t) => i.1)).comap W.canonicalSample ≤ F.filtration t
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro I
  rw [rectangleInformation, MeasurableSpace.comap_comp]
  have hcoords (i : I.filter (fun r => r.stop ≤ t)) :
      Measurable[F.filtration t] (W.value i.1) :=
    (W.adapted i.1).mono (F.filtration.mono (Finset.mem_filter.mp i.2).2) le_rfl
  have htuple : Measurable[F.filtration t]
      (fun (ω : Ω) (i : I.filter (fun r => r.stop ≤ t)) => W.value i.1 ω) := by
    letI : MeasurableSpace Ω := F.filtration t
    exact measurable_pi_lambda _ hcoords
  exact htuple.comap_le

omit [IsProbabilityMeasure P] in
theorem StochasticBasis.measurableSet_filtration_congr_ae {t : ℝ} (ht : 0 ≤ t)
    {A B : Set Ω} (hB : MeasurableSet[F.filtration t] B) (hAB : A =ᵐ[P] B) :
    MeasurableSet[F.filtration t] A := by
  obtain ⟨h₁, h₂⟩ := ae_eq_set.mp hAB
  have hAb := F.filtration.mono ht _ (F.complete₀ _ h₁)
  have hBa := F.filtration.mono ht _ (F.complete₀ _ h₂)
  have hset : A = (B \ (B \ A)) ∪ (A \ B) := by
    ext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  rw [hset]
  exact (hB.diff hBa).union hAb

private theorem WhiteNoise.measurable_sample_completePast (W : WhiteNoise F) {t : ℝ}
    (ht : 0 ≤ t) : Measurable[F.filtration t, gaussianRectangleCompletePast t] W.canonicalSample := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := hA
  exact StochasticBasis.measurableSet_filtration_congr_ae ht (W.measurable_rawSample_past t hB)
    (hAB.comp_tendsto W.rawSample_tendsto_ae)

/-- Recording the coordinates is measure preserving on the completed
canonical space, so it also transports every canonical null set. -/
theorem WhiteNoise.measurePreserving_canonicalSample (W : WhiteNoise F) :
    MeasurePreserving W.canonicalSample P gaussianNoiseMeasure := by
  have hMeas : Measurable W.canonicalSample := by
    intro A hA
    obtain ⟨B, hB, hAB⟩ := hA
    have hpreB : MeasurableSet (W.canonicalSample ⁻¹' B) := W.measurable_rawSample hB
    have hpre : W.canonicalSample ⁻¹' A =ᵐ[P] W.canonicalSample ⁻¹' B :=
      hAB.comp_tendsto W.rawSample_tendsto_ae
    obtain ⟨h₁, h₂⟩ := ae_eq_set.mp hpre
    have h₁m := F.filtration.le 0 _ (F.complete₀ _ h₁)
    have h₂m := F.filtration.le 0 _ (F.complete₀ _ h₂)
    let U := W.canonicalSample ⁻¹' A
    let V := W.canonicalSample ⁻¹' B
    have heq : U = (V \ (V \ U)) ∪ (U \ V) := by
      ext ω
      by_cases hu : ω ∈ U <;> by_cases hv : ω ∈ V <;> simp [hu, hv]
    rw [show W.canonicalSample ⁻¹' A = U from rfl, heq]
    exact (hpreB.diff h₂m).union h₁m
  refine ⟨hMeas, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hMeas hA]
  obtain ⟨B, hB, hAB⟩ := hA
  change P (W.canonicalSample ⁻¹' A) = gaussianRectangleNoiseLaw A
  have hpre : W.canonicalSample ⁻¹' A =ᵐ[P] W.canonicalSample ⁻¹' B :=
    hAB.comp_tendsto W.rawSample_tendsto_ae
  rw [measure_congr hpre, measure_congr hAB]
  change P (W.rawSample ⁻¹' B) = gaussianRectangleNoiseLaw B
  rw [← Measure.map_apply W.measurable_rawSample hB, W.map_canonicalSample_raw]

/-- The canonical record respects the completed right-continuous past. -/
theorem WhiteNoise.measurable_canonicalSample_filtration (W : WhiteNoise F) {t : ℝ}
    (ht : 0 ≤ t) :
    Measurable[F.filtration t, gaussianNoiseBasis.filtration t] W.canonicalSample := by
  intro A hA
  apply F.rightContinuous t ht
  intro r hr
  exact W.measurable_sample_completePast (ht.trans hr.le)
    (gaussianNoiseBasis_filtration_le t r hr A hA)

/-- All recorded coordinates of the white noise are jointly independent
of the time-zero information, including on the completed recording
space. -/
theorem WhiteNoise.indep_canonicalSample_initial (W : WhiteNoise F) :
    Indep ((inferInstance : MeasurableSpace GaussianNoiseSample).comap W.canonicalSample)
      (F.filtration 0) P := by
  classical
  let I (J : Finset Rectangle) : MeasurableSpace Ω :=
    (inferInstance : MeasurableSpace (J → ℝ)).comap (fun ω j => W.value j.1 ω)
  have hI (J : Finset Rectangle) : I J ≤ (inferInstance : MeasurableSpace Ω) :=
    (measurable_pi_lambda _ fun j : J => (W.adapted j.1).mono (F.filtration.le _) le_rfl).comap_le
  have hm : Monotone I := by
    intro J K hJK
    let f (x : K → ℝ) (j : J) : ℝ := x ⟨j.1, hJK j.2⟩
    have hf : Measurable f := measurable_pi_lambda _ fun j => measurable_pi_apply (⟨j.1, hJK j.2⟩ : K)
    change (inferInstance : MeasurableSpace (J → ℝ)).comap
      (f ∘ fun ω (j : K) => W.value j.1 ω) ≤ I K
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  have hfin (J : Finset Rectangle) : Indep (I J) (F.filtration 0) P := by
    let e := (Fintype.equivFin J).symm
    have he : Measurable (fun u : Fin (Fintype.card J) → ℝ => fun j : J => u (e.symm j)) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (e.symm j)
    have hbase := W.independentFuture 0 le_rfl (Fintype.card J) (fun j => (e j).1)
      (fun j => (e j).1.nonneg_start)
    apply indep_of_indep_of_le_left hbase.symm
    change (inferInstance : MeasurableSpace (J → ℝ)).comap (fun ω j => W.value j.1 ω) ≤ _
    have heq : (fun ω (j : J) => W.value j.1 ω) =
        (fun u j => u (e.symm j)) ∘ fun ω j => W.value (e j).1 ω := by
      funext ω j
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono he.comap_le
  have hjoin : Indep (⨆ J, I J) (F.filtration 0) P :=
    indep_iSup_of_monotone hfin hI (F.filtration.le 0) hm
  let value (r : Rectangle) := W.value r
  have hCoord (r : Rectangle) : Measurable[(⨆ J, I J), borel ℝ] (value r) := by
    let J : Finset Rectangle := {r}
    let j : J := ⟨r, Finset.mem_singleton_self _⟩
    have hj : Measurable[I J, (inferInstance : MeasurableSpace (J → ℝ))]
        (fun ω (i : J) => value i.1 ω) :=
      Measurable.of_comap_le (show I J ≤ I J from le_rfl)
    exact ((measurable_pi_apply j).comp hj).mono (le_iSup I J) le_rfl
  let raw : Ω → Rectangle → ℝ := W.rawSample
  have hRaw : Measurable[(⨆ J, I J), inferInstance] W.rawSample := by
    letI : MeasurableSpace Ω := ⨆ J, I J
    exact measurable_pi_lambda raw hCoord
  rw [Indep_iff] at hjoin ⊢
  intro A B hA hB
  obtain ⟨U, hU, rfl⟩ := measurableSet_comap.mp hA
  obtain ⟨V, hV, hUV⟩ := hU
  have hpre : W.canonicalSample ⁻¹' U =ᵐ[P] W.canonicalSample ⁻¹' V :=
    hUV.comp_tendsto W.rawSample_tendsto_ae
  rw [measure_congr (hpre.inter EventuallyEq.rfl), measure_congr hpre]
  exact hjoin _ _ (hRaw hV) hB

/-- The canonical noise record and any time-zero seed have their
product law. -/
theorem WhiteNoise.map_seed_canonicalSample {Seed : Type} [MeasurableSpace Seed]
    (W : WhiteNoise F) {seed : Ω → Seed} (hseed : Measurable[F.filtration 0] seed) :
    P.map (fun ω => (seed ω, W.canonicalSample ω)) = (P.map seed).prod gaussianNoiseMeasure := by
  have hN := W.measurePreserving_canonicalSample
  have hS : AEMeasurable seed P := (hseed.mono (F.filtration.le _) le_rfl).aemeasurable
  have hI : IndepFun seed W.canonicalSample P :=
    indep_of_indep_of_le_left W.indep_canonicalSample_initial.symm hseed.comap_le
  rw [(indepFun_iff_map_prod_eq_prod_map_map hS hN.measurable.aemeasurable).mp hI, hN.map_eq]

end SBM
