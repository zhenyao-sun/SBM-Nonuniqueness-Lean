import SBM.RegularizedUniformResponseMass
import SBM.RegularizedResponseStoppedHeat

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2100000 in
/-- Uniform mass on the shared growth stop for the actual four
ordered prescribed-source fields and their common-noise difference. -/
theorem PrescribedRegularizedMildOn.exists_uniform_later_response_mass
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c d e u v w y : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (X : PrescribedRegularizedMildOn W η T f d w) (Y : PrescribedRegularizedMildOn W η T f e y)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2))
    (he : Measurable[F.predictable] (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hdi : Integrable (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2) (P.prod intensity))
    (hei : Integrable (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2) (P.prod intensity))
    (k : PredictableL2 F) (j : Field Ω)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun z => j z.1 z.2.1 z.2.2)))
    {d₀ : Ω → ℝ} (hd₀ : StronglyMeasurable[F.filtration a] d₀) {L : ℝ} (hdL : ∀ ω, ‖d₀ ω‖ ≤ L)
    {A : ℝ → Ω → ℝ} (hA : Martingale A F.filtration P)
    (hA₀ : ∀ ω, 0 ≤ A T ω) (hAT : (∫ ω, A T ω ∂P) = 1)
    (hAm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then A z.2 z.1 else 0))
    (hAN : ∀ t ∈ Icc a T, A t =ᵐ[P] fun ω => 1 + d₀ ω * W.walshProcess k t ω)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτI : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ)
    (hCap : ∀ ω r, d₀ ω ≠ 0 → r ∈ Icc a (τ ω) → δ ≤ A r ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEQ : likelihoodMeasure P (A T) E ≠ 0)
    (M : ℝ → Ω → ℝ)
    (hMass : ∀ ω ∈ E, 0 < d₀ ω ∧ ∀ r ∈ Icc a T, A r ω = d₀ ω * M r ω)

    {m κ C B : ℝ} (hm : 0 < m) (horizon : m + (T - a) ≤ 1)
    (hκ : κ < 1) (hC : 0 < C) (hB : 0 ≤ B)
    (hFloor : ∀ ω ∈ E, ∀ r ∈ Icc a (τ ω), C * (m + (r - a)) ^ (1 + κ) ≤ M r ω)
    (Z : Field Ω)
    (hZ : ∀ r ∈ Ioc a T, ∀ᵐ ω ∂P, ω ∈ E →
      Integrable (Z ω r) ∧ (∫ x, Z ω r x) = M r ω ∧
        ∀ᵐ x ∂volume, 0 ≤ Z ω r x ∧ j ω r x ^ 2 ≤ Z ω r x)
    (hPosU : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x)
    (hPosV : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ v ω t x)
    (hPosX : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ w ω t x)
    (hPosY : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ y ω t x) :
    let D (ω : Ω) (r x : ℝ) := (u ω r x - v ω r x) + (w ω r x - y ω r x)
    let S (ω : Ω) (r x : ℝ) := (b ω r x - c ω r x) + (d ω r x - e ω r x)
    let σ (ω : Ω) (r x : ℝ) :=
      (regularizedCoeff η (u ω r x) - regularizedCoeff η (v ω r x)) +
      (regularizedCoeff η (w ω r x) - regularizedCoeff η (y ω r x))
    let Q₀ := (likelihoodMeasure P (A T))[|E]
    (∀ t ∈ Icc a T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ D ω t x ∧ σ ω t x ^ 2 ≤ 2 * D ω t x) →
    (∀ x, ∀ᵐ ω ∂Q₀, D ω a x = 0) →
    (∀ᵐ ω ∂Q₀, (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ B) →
    ∃ V : ℝ → Ω → ℝ,
      (∀ᵐ ω ∂Q₀, ContinuousOn (V · ω) (Icc a T) ∧ ∀ t ∈ Icc a T, 0 ≤ V t ω) ∧
      (∀ r ∈ Icc a T, V r =ᵐ[Q₀] fun ω => ∫ x, D ω r x) ∧
      ∀ r ∈ Icc a T, let H (ω : Ω) := V (min r (τ ω)) ω
        Integrable H Q₀ ∧ (∫ ω, H ω ∂Q₀) ≤ 2 * B + (2 * Real.sqrt (2 / C) / (1 - κ)) ^ 2 := by
  intro D S σ Q₀ hOrder hZero hBudget
  let J (r : ℝ) (ω : Ω) := ∫ x, D ω r x
  have hSm : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) :=
    (((hb.sub hc).add (hd.sub he)).mono F.predictable_le le_rfl)
  have hSI : Integrable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) (P.prod intensity) :=
    (hbi.sub hci).add (hdi.sub hei)
  obtain ⟨g, hg, hRI, hJ⟩ := U.exists_response_mass_process hη ha haT hf hfI V X Y
    hb hc hd he hbi hci hdi hei hPosU hPosV hPosX hPosY
  have hZeroK (p : Ω × SpaceTime) (hp : p.2.1 ∈ Ioc 0 a) : k.val p = 0 := by
    rw [hk, indicator_of_notMem]
    exact fun h => h ⟨mem_univ _, hp, mem_univ _⟩
  have hZeroG (p : Ω × SpaceTime) (hp : p.2.1 ∈ Ioc 0 a) : g.val p = 0 := by
    rw [hg, indicator_of_notMem]
    exact fun h => h ⟨mem_univ _, hp, mem_univ _⟩
  have hUmap (t : ℝ) : Measurable (fun z : Ω × ℝ => D z.1 t z.2) :=
    (((U.predictable.sub V.predictable).add (X.predictable.sub Y.predictable)).mono
      F.predictable_le le_rfl).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hσmap (t : ℝ) : Measurable (fun z : Ω × ℝ => σ z.1 t z.2) := by
    have hfield {v' : Field Ω}
        (hp : Measurable[F.predictable] (fun z : Ω × SpaceTime => v' z.1 z.2.1 z.2.2)) :
        Measurable (fun z : Ω × ℝ => regularizedCoeff η (v' z.1 t z.2)) :=
      (show Continuous (regularizedCoeff η) from
        (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub
          continuous_const).measurable.comp ((hp.mono F.predictable_le le_rfl).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    exact ((hfield U.predictable).sub (hfield V.predictable)).add
      ((hfield X.predictable).sub (hfield Y.predictable))
  have hOrd (t : ℝ) (ht : t ∈ Icc a T) : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume,
      0 ≤ D ω t x ∧ σ ω t x ^ 2 ≤ 2 * D ω t x := by
    have hMeas : MeasurableSet {z : Ω × ℝ | 0 ≤ D z.1 t z.2 ∧ σ z.1 t z.2 ^ 2 ≤ 2 * D z.1 t z.2} :=
      (measurableSet_le measurable_const (hUmap t)).inter
        (measurableSet_le ((hσmap t).pow_const 2) ((hUmap t).const_mul 2))
    exact (Measure.ae_ae_comm hMeas).2 (ae_of_all _ (hOrder t ht))
  have hJ₀ : ∀ᵐ ω ∂Q₀, J a ω = 0 := by
    have hM : MeasurableSet {z : Ω × ℝ | D z.1 a z.2 = 0} :=
      measurableSet_eq_fun (hUmap a) measurable_const
    filter_upwards [(Measure.ae_ae_comm (μ := Q₀) (ν := volume) hM).2 (ae_of_all _ hZero)] with ω hz
    exact (integral_congr_ae hz).trans (integral_zero _ _)
  apply W.exists_uniform_response_mass_on_shared_stop ha.le haT g k hZeroG hZeroK
    hd₀ hdL hA hA₀ hAT hAm hAN hτ hτI hδ hCap hE hEQ J S hSm hSI hB hBudget hRI hJ
    (fun t ht => (hOrd t ht).mono fun ω hw => integral_nonneg_of_ae (hw.mono fun _ hx => hx.1))
    hm horizon hκ hC (j := j) (σ := σ) (U := D) (Z := Z) (M := M) hg hk (fun _ _ => rfl) ?_ hJ₀
  intro r hr
  have hr' : r ∈ Ioc 0 T := ⟨ha.trans hr.1, hr.2⟩
  have hU := (U.integrable_and_integral_spatial_field hr'.1 hr'.2 hf hfI hb hbi (hPosU r hr')).1
  have hV := (V.integrable_and_integral_spatial_field hr'.1 hr'.2 hf hfI hc hci (hPosV r hr')).1
  have hX := (X.integrable_and_integral_spatial_field hr'.1 hr'.2 hf hfI hd hdi (hPosX r hr')).1
  have hY := (Y.integrable_and_integral_spatial_field hr'.1 hr'.2 hf hfI he hei (hPosY r hr')).1
  filter_upwards [hU.prod_right_ae, hV.prod_right_ae, hX.prod_right_ae, hY.prod_right_ae,
    hOrd r ⟨hr.1.le, hr.2⟩, hZ r hr] with ω hu hv hw hy hp hz hEω hrs
  obtain ⟨hZi, hM, hZj⟩ := hz hEω
  obtain ⟨hdω, hDen⟩ := hMass ω hEω
  exact ⟨hdω, hDen r ⟨hr.1.le, hr.2⟩, (hu.sub hv).add (hw.sub hy), hZi,
    hp.mono (fun _ h => h.1), hZj.mono (fun _ h => h.1), hM,
    hFloor ω hEω r ⟨hr.1.le, hrs⟩, hZj.mono (fun _ h => h.2), hp.mono (fun _ h => h.2)⟩

end SBM
