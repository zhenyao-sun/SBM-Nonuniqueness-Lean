import SBM.WalshStoppingLocality

open MeasureTheory ProbabilityTheory Set Filter Topology
open SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- A compact spatial maximum is adapted and continuous on the time slab. -/
private theorem compactFieldMaximum {a b : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (u : Field Ω)
    (hc : ∀ ω, ContinuousOn (fun p : ℝ × ℝ => u ω p.1 p.2) (Icc a b ×ˢ K))
    (hm : ∀ t ∈ Icc a b, ∀ x ∈ K, Measurable[F.filtration t] (fun ω => u ω t x)) :
    (∀ ω, ContinuousOn (fun t => sSup (u ω t '' K)) (Icc a b)) ∧
    ∀ t ∈ Icc a b, Measurable[F.filtration t] (fun ω => sSup (u ω t '' K)) := by
  classical
  have hCont (ω : Ω) : Continuous (fun p : Icc a b × K => u ω p.1 p.2) :=
    (hc ω).comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, p.2.property⟩)
  constructor
  · intro ω
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have h := (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup
      (f := fun (t : Icc a b) (x : K) => u ω t x) (hCont ω)
    rw [continuousOn_iff_continuous_restrict]
    convert h using 1
    ext t
    have he : u ω t '' K = (fun x : K => u ω t x) '' univ := by
      ext x
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨y, hy, he⟩ => ⟨⟨y, hy⟩, he⟩, fun ⟨y, he⟩ => ⟨y, y.property, he⟩⟩
    exact congrArg sSup he
  · intro t ht
    letI : Nonempty K := hne.to_subtype
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
    letI : MeasurableSpace Ω := F.filtration t
    have heq (ω : Ω) : sSup (u ω t '' K) = ⨆ n, u ω t (d n) := by
      have hcx : Continuous (fun x : K => u ω t x) := (hCont ω).comp ((continuous_const (y := (⟨t, ht⟩ : Icc a b))).prodMk (continuous_id : Continuous (id : K → K)))
      have hB := hK.bddAbove_image (show ContinuousOn (u ω t) K from
        (hc ω).comp ((continuous_const (y := t)).prodMk (continuous_id : Continuous (id : ℝ → ℝ))).continuousOn (fun y hy => ⟨ht, hy⟩))
      have hdB : BddAbove (range fun n => u ω t (d n)) :=
        hB.mono (by rintro _ ⟨n, rfl⟩; exact mem_image_of_mem _ (d n).property)
      apply le_antisymm
      · apply csSup_le (hne.image (u ω t))
        rintro _ ⟨x, hx, rfl⟩
        have hclosed := isClosed_le hcx (continuous_const (y := ⨆ n, u ω t (d n)))
        have hsub : range d ⊆ {x : K | u ω t x ≤ ⨆ n, u ω t (d n)} := by
          rintro _ ⟨n, rfl⟩
          exact le_ciSup hdB n
        exact hclosed.closure_subset_iff.mpr hsub (hd ⟨x, hx⟩)
      · exact ciSup_le fun n => le_csSup hB (mem_image_of_mem _ (d n).property)
    simp_rw [heq]
    exact Measurable.iSup fun n => hm t ht (d n) (d n).property

/-- A tested Walsh increment vanishes on samples for which the full
spatial support stays strictly negative throughout the increment. -/
theorem WhiteNoise.integral_eq_zero_of_negative_cylinder (W : WhiteNoise F)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {K : Set ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (u : Field Ω)
    (hc : ∀ ω, ContinuousOn (fun p : ℝ × ℝ => u ω p.1 p.2) (Icc a b ×ˢ K))
    (hm : ∀ t ∈ Icc a b, ∀ x ∈ K, Measurable[F.filtration t] (fun ω => u ω t x))
    (g : PredictableL2 F)
    (hg : ∀ z : Ω × SpaceTime, g.val z ≠ 0 →
      z.2.1 ∈ Ioc a b ∧ z.2.2 ∈ K ∧ 0 < u z.1 z.2.1 z.2.2) :
    ∀ᵐ ω ∂P, (∀ t ∈ Icc a b, ∀ x ∈ K, u ω t x < 0) →
      W.walshIntegral.integral g ω = 0 := by
  classical
  let q (ω : Ω) (t : ℝ) := sSup (u ω t '' K)
  let hit (ω : Ω) := {r ∈ Icc a b | 0 ≤ q ω r}
  let τ (ω : Ω) := clampedFirstHit b (hit ω)
  obtain ⟨hqC, hqM⟩ := compactFieldMaximum hK hne u hc hm
  have hτ : IsStoppingTime F.filtration τ := isStoppingTime_clampedFirstHit F.filtration hab hqM hqC
  have hs (ω : Ω) := clampedFirstHit_spec hab (hits := hit ω) (fun _ h => h.1)
  have hτ₀ (ω : Ω) : 0 ≤ τ ω := ha.trans (hs ω).1.1
  have hcut (z : Ω × SpaceTime) (hz : b < z.2.1) : g.val z = 0 := by
    by_contra hn
    exact (not_le_of_gt hz) (hg z hn).1.2
  let k := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
  have hk : k.val = fun _ => 0 := by
    funext z
    change ({z | z.2.1 ≤ τ z.1}).indicator g.val z = 0
    by_cases hz : z.2.1 ≤ τ z.1
    · rw [Set.indicator_of_mem (show z ∈ {z | z.2.1 ≤ τ z.1} from hz)]
      by_contra hn
      obtain ⟨hr, hx, hpos⟩ := hg z hn
      have hlo (r : ℝ) (h₁ : a ≤ r) (h₂ : r < z.2.1) : q z.1 r < 0 := by
        by_contra hh
        have hh' : r ∈ hit z.1 := ⟨⟨h₁, h₂.le.trans hr.2⟩, le_of_not_gt hh⟩
        exact (not_le_of_gt (h₂.trans_le hz)) ((hs z.1).2.1 r hh')
      have hq : q z.1 z.2.1 ≤ 0 := by
        have hC := (hqC z.1 z.2.1 ⟨hr.1.le, hr.2⟩).mono
          (show Ico a z.2.1 ⊆ Icc a b from fun r h => ⟨h.1, h.2.le.trans hr.2⟩)
        haveI : NeBot (𝓝[Ico a z.2.1] z.2.1) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by
            rw [closure_Ico hr.1.ne]
            exact ⟨hr.1.le, le_rfl⟩)
        apply le_of_tendsto hC
        exact eventually_nhdsWithin_of_forall fun r hr' => (hlo r hr'.1 hr'.2).le
      exact (not_lt_of_ge hq) (hpos.trans_le (le_csSup
        (hK.bddAbove_image ((hc z.1).comp ((continuous_const (y := z.2.1)).prodMk (continuous_id : Continuous (id : ℝ → ℝ))).continuousOn
          (fun y hy => ⟨⟨hr.1.le, hr.2⟩, hy⟩))) (mem_image_of_mem _ hx)))
    · exact Set.indicator_of_notMem (show z ∉ {z | z.2.1 ≤ τ z.1} from hz) _
  have hI : W.walshIntegral.integral k = 0 := by
    simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 g g k
      (ae_of_all _ fun z => by rw [hk]; simp)
  have hAgreement := W.integral_restrict_throughStoppingTime_ae_agrees hτ hτ₀ g b hcut
  change ∀ᵐ ω ∂P, b ≤ τ ω → W.walshIntegral.integral k ω = _ at hAgreement
  rw [hI] at hAgreement
  filter_upwards [hAgreement, Lp.coeFn_zero ℝ 2 P] with ω hω hz hneg
  have he : hit ω = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun r hr => ?_
    have hx := hK.exists_sSup_image_eq_and_ge hne
      ((hc ω).comp ((continuous_const (y := r)).prodMk (continuous_id : Continuous (id : ℝ → ℝ))).continuousOn
        (fun y hy => ⟨hr.1, hy⟩))
    obtain ⟨x, hx, heq, _⟩ := hx
    change q ω r = u ω r x at heq
    exact (not_lt_of_ge hr.2) (heq.symm ▸ hneg r hr.1 x hx)
  have hb : τ ω = b := by simp [τ, he, clampedFirstHit]
  exact ((hω hb.ge).symm.trans hz)

end SBM
