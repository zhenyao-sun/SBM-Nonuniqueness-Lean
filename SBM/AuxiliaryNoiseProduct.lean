import SBM.CanonicalNoiseRealization
import SBM.DiscreteSeedWhiteNoise

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped Topology

namespace SBM

variable {Ω Seed : Type} [mΩ : MeasurableSpace Ω] [mSeed : MeasurableSpace Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Seed} [IsProbabilityMeasure ν]
variable {F : StochasticBasis Ω P}

/-- The completed product with an arbitrary independent auxiliary seed. -/
abbrev AuxiliarySample (P : Measure Ω) (ν : Measure Seed) :=
  NullMeasurableSpace (Ω × Seed) (P.prod ν)

noncomputable def auxiliaryMeasure (P : Measure Ω) (ν : Measure Seed) :
    Measure (AuxiliarySample P ν) := (P.prod ν).completion

instance : IsProbabilityMeasure (auxiliaryMeasure P ν) := ⟨by
  change P.prod ν univ = 1
  exact measure_univ⟩

/-- Projection onto the original sample. -/
def auxiliaryFst (p : AuxiliarySample P ν) : Ω := p.1

/-- Projection onto the independent seed. -/
def auxiliarySnd (p : AuxiliarySample P ν) : Seed := p.2

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
private theorem measurable_auxiliary_fst :
    Measurable (auxiliaryFst : AuxiliarySample P ν → Ω) := by
  have h : Measurable (Prod.fst : Ω × Seed → Ω) := measurable_fst
  exact h.mono le_eventuallyMeasurableSpace le_rfl

omit [IsProbabilityMeasure P] in
/-- The original sample coordinate retains its law on the completed
independent product. -/
theorem measurePreserving_auxiliary_fst :
    MeasurePreserving (auxiliaryFst : AuxiliarySample P ν → Ω) (auxiliaryMeasure P ν) P := by
  refine ⟨measurable_auxiliary_fst, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_auxiliary_fst hA]
  exact (measurePreserving_fst (μ := P) (ν := ν)).measure_preimage hA.nullMeasurableSet

/-- The auxiliary coordinate also retains its given law. -/
theorem measurePreserving_auxiliary_snd :
    MeasurePreserving (auxiliarySnd : AuxiliarySample P ν → Seed) (auxiliaryMeasure P ν) ν := by
  have hs : Measurable (Prod.snd : Ω × Seed → Seed) := measurable_snd
  have h : Measurable (auxiliarySnd : AuxiliarySample P ν → Seed) :=
    hs.mono le_eventuallyMeasurableSpace le_rfl
  refine ⟨h, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply h hA]
  exact (measurePreserving_snd (μ := P) (ν := ν)).measure_preimage hA.nullMeasurableSet

/-- The past after adjoining the auxiliary coordinate and all null
sets of the joint sample law. -/
noncomputable def StochasticBasis.auxiliaryCompletePast (F : StochasticBasis Ω P)
    (ν : Measure Seed) (t : ℝ) : MeasurableSpace (AuxiliarySample P ν) :=
  eventuallyMeasurableSpace ((F.filtration t).prod mSeed) (ae (P.prod ν))

omit mΩ in
private theorem auxiliary_prod_mono {m₁ m₂ : MeasurableSpace Ω} (h : m₁ ≤ m₂) :
    m₁.prod mSeed ≤ m₂.prod mSeed :=
  sup_le_sup (MeasurableSpace.comap_mono h) le_rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
private theorem StochasticBasis.auxiliaryCompletePast_mono (F : StochasticBasis Ω P) :
    Monotone (F.auxiliaryCompletePast ν) := by
  intro t r htr A hA
  obtain ⟨B, hB, he⟩ := hA
  exact ⟨B, (auxiliary_prod_mono (F.filtration.mono htr)) _ hB, he⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
private theorem StochasticBasis.auxiliaryCompletePast_le (F : StochasticBasis Ω P) (t : ℝ) :
    F.auxiliaryCompletePast ν t ≤ (inferInstance : MeasurableSpace (AuxiliarySample P ν)) := by
  intro A hA
  obtain ⟨B, hB, he⟩ := hA
  exact ⟨B, (auxiliary_prod_mono (F.filtration.le t)) _ hB, he⟩

/-- The right-continuous completed filtration of the original noise and
an arbitrary independent time-zero seed. -/
noncomputable def StochasticBasis.withAuxiliary (F : StochasticBasis Ω P)
    (ν : Measure Seed) : StochasticBasis (AuxiliarySample P ν) (auxiliaryMeasure P ν) where
  filtration :=
    { seq := fun t => ⨅ r : Ioi t, F.auxiliaryCompletePast ν r.1
      mono' := by
        intro t u htu
        exact le_iInf fun r => iInf_le (fun q : Ioi t => F.auxiliaryCompletePast ν q.1)
          ⟨r.1, htu.trans_lt r.2⟩
      le' := fun t => (iInf_le (fun r : Ioi t => F.auxiliaryCompletePast ν r.1)
        ⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩).trans (F.auxiliaryCompletePast_le (ν := ν) (t + 1)) }
  complete₀ := by
    intro A hA
    apply measurableSet_iInf.mpr
    intro r
    exact ⟨∅, @MeasurableSet.empty _ ((F.filtration r.1).prod mSeed), ae_eq_empty.mpr hA⟩
  rightContinuous := by
    intro t _ A hA
    apply measurableSet_iInf.mpr
    intro r
    let u := (t + r.1) / 2
    have hr : t < r.1 := r.2
    have hu : t < u := by unfold u; linarith
    have hur : u < r.1 := by unfold u; linarith
    exact measurableSet_iInf.mp (hA u hu) ⟨r.1, hur⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
/-- The first projection respects the complete enlarged filtration. -/
theorem StochasticBasis.measurable_auxiliary_fst_filtration (F : StochasticBasis Ω P)
    (t : ℝ) : Measurable[(F.withAuxiliary ν).filtration t, F.filtration t] auxiliaryFst := by
  apply Measurable.of_comap_le
  change _ ≤ ⨅ r : Ioi t, F.auxiliaryCompletePast ν r.1
  apply le_iInf
  intro r
  have h : Measurable[(F.filtration r.1).prod mSeed, F.filtration r.1]
      (Prod.fst : Ω × Seed → Ω) := measurable_fst
  exact ((MeasurableSpace.comap_mono (F.filtration.mono r.2.le)).trans h.comap_le).trans
    le_eventuallyMeasurableSpace

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
/-- The auxiliary seed is measurable at time zero. -/
theorem StochasticBasis.measurable_auxiliary_seed (F : StochasticBasis Ω P) :
    Measurable[(F.withAuxiliary ν).filtration 0] auxiliarySnd := by
  apply Measurable.of_comap_le
  change _ ≤ ⨅ r : Ioi (0 : ℝ), F.auxiliaryCompletePast ν r.1
  apply le_iInf
  intro r
  have h : Measurable[(F.filtration r.1).prod mSeed] (Prod.snd : Ω × Seed → Seed) := measurable_snd
  exact h.comap_le.trans le_eventuallyMeasurableSpace

/-- The pair of original sample and seed has their product law. -/
theorem auxiliary_joint_law :
    (auxiliaryMeasure P ν).map (fun p => (auxiliaryFst p, auxiliarySnd p)) = P.prod ν := by
  have h : Measurable (fun p : AuxiliarySample P ν => (auxiliaryFst p, auxiliarySnd p)) :=
    measurePreserving_auxiliary_fst.measurable.prodMk measurePreserving_auxiliary_snd.measurable
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply h hA]
  rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
private theorem StochasticBasis.auxiliary_filtration_le (F : StochasticBasis Ω P)
    {t r : ℝ} (h : t < r) : (F.withAuxiliary ν).filtration t ≤ F.auxiliaryCompletePast ν r := by
  change (⨅ r : Ioi t, F.auxiliaryCompletePast ν r.1) ≤ _
  exact iInf_le (fun r : Ioi t => F.auxiliaryCompletePast ν r.1) ⟨r, h⟩

/-- A finite future noise tuple is independent of the completed
enlarged past before taking its right limit. -/
theorem WhiteNoise.indep_auxiliaryCompletePast_future (W : WhiteNoise F)
    {t : ℝ} (ht : 0 ≤ t) {ι : Type*} [Fintype ι]
    (R : ι → Rectangle) (hR : ∀ i, t ≤ (R i).start) :
    Indep (F.auxiliaryCompletePast ν t)
      (MeasurableSpace.comap (fun (p : AuxiliarySample P ν) i => W.value (R i) p.1) inferInstance)
      (auxiliaryMeasure P ν) := by
  classical
  let X (ω : Ω) (i : ι) := W.value (R i) ω
  have hX : Measurable X := measurable_pi_lambda _ fun i => W.measurable_value (R i)
  let e := Fintype.equivFin ι
  let Y (ω : Ω) (i : Fin (Fintype.card ι)) := W.value (R (e.symm i)) ω
  have hI' := W.independentFuture t ht (Fintype.card ι) (R ∘ e.symm) (fun i => hR (e.symm i))
  have hread : Measurable (fun z : Fin (Fintype.card ι) → ℝ => fun i : ι => z (e i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  have hsub : MeasurableSpace.comap X inferInstance ≤ MeasurableSpace.comap Y inferInstance := by
    have heq : X = (fun z : Fin (Fintype.card ι) → ℝ => fun i : ι => z (e i)) ∘ Y := by
      funext ω i
      simp [X, Y]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hread.comap_le
  have hI := indep_of_indep_of_le_right hI' hsub
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨A', hA', hAA'⟩ := hA
  obtain ⟨C, hC, rfl⟩ := measurableSet_comap.mp hB
  let D := X ⁻¹' C
  have hDm : MeasurableSet D := hX hC
  have hD : MeasurableSet[MeasurableSpace.comap X inferInstance] D :=
    measurableSet_comap.mpr ⟨C, hC, rfl⟩
  have hAm : @MeasurableSet (Ω × Seed) (mΩ.prod mSeed) A' :=
    (auxiliary_prod_mono (F.filtration.le t)) _ hA'
  change (P.prod ν) (A ∩ Prod.fst ⁻¹' D) = (P.prod ν) A * (P.prod ν) (Prod.fst ⁻¹' D)
  have hAB : (A ∩ Prod.fst ⁻¹' D : Set (Ω × Seed)) =ᵐ[P.prod ν]
      (A' ∩ Prod.fst ⁻¹' D : Set (Ω × Seed)) :=
    hAA'.inter (EventuallyEq.refl _ _)
  have hAeq : (P.prod ν) A = (P.prod ν) A' := measure_congr hAA'
  rw [measure_congr hAB, hAeq]
  have hBD : (P.prod ν) (Prod.fst ⁻¹' D) = P D :=
    (measurePreserving_fst (μ := P) (ν := ν)).measure_preimage hDm.nullMeasurableSet
  rw [hBD, Measure.prod_apply_symm (hAm.inter (measurable_fst hDm)), Measure.prod_apply_symm hAm]
  have hfactor (e : Seed) :
      P ((fun ω => (ω, e)) ⁻¹' (A' ∩ Prod.fst ⁻¹' D)) =
        P ((fun ω => (ω, e)) ⁻¹' A') * P D := by
    change P (((fun ω => (ω, e)) ⁻¹' A') ∩ D) = _
    have hsec : Measurable[(F.filtration t), (F.filtration t).prod mSeed] (fun ω : Ω => (ω, e)) :=
      measurable_id.prodMk measurable_const
    exact (Indep_iff _ _ _).mp hI _ _ (hsec hA') hD
  simp_rw [hfactor]
  exact lintegral_mul_const _ (measurable_measure_prodMk_right hAm)


/-- Independent auxiliary randomness leaves the future white noise
independent even after completion and taking the right-continuous past. -/
theorem WhiteNoise.indep_auxiliary_future (W : WhiteNoise F) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (R : Fin n → Rectangle) (hR : ∀ i, t ≤ (R i).start) :
    Indep ((F.withAuxiliary ν).filtration t)
      (MeasurableSpace.comap (fun (p : AuxiliarySample P ν) i => W.value (R i) p.1) inferInstance)
      (auxiliaryMeasure P ν) := by
  classical
  let s (k : ℕ) := t + (1 / 2 : ℝ) ^ k
  have hspos (k : ℕ) : t < s k := lt_add_of_pos_right _ (by positivity)
  have hanti : Antitone s := by
    intro i j hij
    exact add_le_add_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) _
  let G (p : ℕ × Fin n) := (R p.2).after (s p.1)
  let Y (p : ℕ × Fin n) (ω : AuxiliarySample P ν) := W.value (G p) (auxiliaryFst ω)
  let ℐ (I : Finset (ℕ × Fin n)) :=
    MeasurableSpace.comap (fun ω (p : I) => Y p.1 ω) inferInstance
  have hℐle (I : Finset (ℕ × Fin n)) : ℐ I ≤ (inferInstance : MeasurableSpace (AuxiliarySample P ν)) := by
    have h : Measurable (fun ω (p : I) => Y p.1 ω) := measurable_pi_lambda _ fun p =>
      (W.measurable_value (G p.1)).comp measurable_auxiliary_fst
    exact h.comap_le
  have hℐmono : Monotone ℐ := by
    intro I J hIJ
    let f (p : I) : J := ⟨p.1, hIJ p.2⟩
    have hf : Measurable (fun z : J → ℝ => fun p : I => z (f p)) :=
      measurable_pi_lambda _ fun p => measurable_pi_apply (f p)
    change MeasurableSpace.comap (fun ω (p : I) => Y p.1 ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (p : J) => Y p.1 ω) inferInstance
    change MeasurableSpace.comap
      ((fun z : J → ℝ => fun p : I => z (f p)) ∘ (fun ω (p : J) => Y p.1 ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  have hfinite (I : Finset (ℕ × Fin n)) :
      Indep (ℐ I) ((F.withAuxiliary ν).filtration t) (auxiliaryMeasure P ν) := by
    let k := I.sup Prod.fst
    have hstart (p : I) : s k ≤ (G p.1).start :=
      (hanti (Finset.le_sup (f := Prod.fst) p.2)).trans (le_max_right _ _)
    exact (indep_of_indep_of_le_left
      (W.indep_auxiliaryCompletePast_future (ν := ν) (ht.trans (hspos k).le)
        (fun p : I => G p.1) hstart)
      (F.auxiliary_filtration_le (ν := ν) (hspos k))).symm
  have hindep : Indep ((F.withAuxiliary ν).filtration t) (⨆ I, ℐ I) (auxiliaryMeasure P ν) :=
    (indep_iSup_of_monotone (μ := auxiliaryMeasure P ν) hfinite hℐle
      ((F.withAuxiliary ν).filtration.le t) hℐmono).symm
  have hY (k : ℕ) (j : Fin n) : Measurable[(⨆ I, ℐ I)] (Y (k, j)) := by
    let I : Finset (ℕ × Fin n) := {(k, j)}
    let p : I := ⟨(k, j), Finset.mem_singleton_self _⟩
    have hI : Measurable[ℐ I] (fun ω (i : I) => Y i.1 ω) := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply p).comp hI).mono (le_iSup ℐ I) le_rfl
  let X (ω : AuxiliarySample P ν) (j : Fin n) := liminf (fun k => Y (k, j) ω) atTop
  have hXm : Measurable[(⨆ I, ℐ I)] X := by
    letI : MeasurableSpace (AuxiliarySample P ν) := ⨆ I, ℐ I
    exact measurable_pi_lambda _ fun j => Measurable.liminf (fun k => hY k j)
  have hclip (r : Rectangle) (hr : t ≤ r.start) :
      ∀ᵐ ω ∂auxiliaryMeasure P ν,
        Tendsto (fun k : ℕ => W.value (r.after (s k)) (auxiliaryFst ω)) atTop
          (𝓝 (W.value r (auxiliaryFst ω))) := by
    have h := Tendsto.eventually W.measurePreserving_canonicalSample.quasiMeasurePreserving.tendsto_ae
      (ae_tendsto_gaussianNoise_after r hr)
    exact Tendsto.eventually
      (measurePreserving_auxiliary_fst (P := P) (ν := ν)).quasiMeasurePreserving.tendsto_ae h
  have hX : X =ᵐ[auxiliaryMeasure P ν] fun ω j => W.value (R j) ω.1 := by
    filter_upwards [ae_all_iff.mpr fun j => hclip (R j) (hR j)] with ω hω
    exact funext fun j => (hω j).liminf_eq
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨C, hCm, rfl⟩ := measurableSet_comap.mp hB
  have hp := hX.symm.preimage C
  calc
    _ = auxiliaryMeasure P ν (A ∩ X ⁻¹' C) :=
      measure_congr ((EventuallyEq.refl _ A).inter hp)
    _ = auxiliaryMeasure P ν A * auxiliaryMeasure P ν (X ⁻¹' C) :=
      (Indep_iff _ _ _).mp hindep A (X ⁻¹' C) hA (hXm hCm)
    _ = _ := congrArg (fun x => auxiliaryMeasure P ν A * x) (measure_congr hp.symm)

/-- Extend white noise to the completed right-continuous product with
any independent auxiliary probability space. -/
noncomputable def WhiteNoise.withAuxiliary (W : WhiteNoise F) (ν : Measure Seed)
    [IsProbabilityMeasure ν] : WhiteNoise (F.withAuxiliary ν) where
  value r ω := W.value r (auxiliaryFst ω)
  adapted r := (W.adapted r).comp (F.measurable_auxiliary_fst_filtration r.stop)
  gaussian n R a := by
    let X (ω : Ω) := ∑ i, a i * W.value (R i) ω
    have hX : Measurable X := Finset.measurable_sum _ fun i _ =>
      (W.measurable_value (R i)).const_mul _
    change (auxiliaryMeasure P ν).map (X ∘ auxiliaryFst) = _
    rw [← Measure.map_map hX measurable_auxiliary_fst,
      (measurePreserving_auxiliary_fst (P := P) (ν := ν)).map_eq]
    exact W.gaussian n R a
  independentFuture t ht n R hR := W.indep_auxiliary_future ht n R hR

end SBM
