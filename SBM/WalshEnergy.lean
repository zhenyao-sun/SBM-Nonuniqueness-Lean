import SBM.WalshMartingale
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SBM

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- Before time (t), measurable predictable sets are measurable for the
product of the filtration at (t) and the space-time Borel sigma algebra. -/
theorem StochasticBasis.measurableSet_inter_timeCut (F : StochasticBasis Ω P)
    (t : ℝ) {E : Set (Ω × SpaceTime)} (hE : MeasurableSet[F.predictable] E) :
    MeasurableSet[(F.filtration t).prod inferInstance] (E ∩ timeCut Ω t) := by
  change MeasurableSpace.GenerateMeasurable F.predictableGenerators E at hE
  have hmono (s : ℝ) (hs : s ≤ t) := F.filtration.mono hs
  letI : MeasurableSpace Ω := F.filtration t
  have hc : MeasurableSet (timeCut Ω t) :=
    MeasurableSet.univ.prod (measurableSet_Ioc.prod MeasurableSet.univ)
  induction hE with
  | basic G hG =>
    rcases hG with ⟨r, A, hA, rfl⟩ | ⟨A, B, hA, hB, rfl⟩
    · by_cases h : r.start ≤ t
      · exact ((hmono r.start h _ hA).prod r.measurableSet_region).inter hc
      · have he : A ×ˢ r.region ∩ timeCut Ω t = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro z ⟨hzr, hzc⟩
          exact h (hzr.2.1.1.le.trans hzc.2.1.2)
        rw [he]
        exact MeasurableSet.empty
    · have he : A ×ˢ ({0} ×ˢ B) ∩ timeCut Ω t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro z ⟨hzr, hzc⟩
        have hzero : z.2.1 = 0 := hzr.2.1
        exact (ne_of_gt hzc.2.1.1) hzero
      rw [he]
      exact MeasurableSet.empty
  | empty => simp
  | compl G _ hG =>
    have he : Gᶜ ∩ timeCut Ω t = timeCut Ω t \ (G ∩ timeCut Ω t) := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_diff]
      tauto
    rw [he]
    exact hc.diff hG
  | iUnion G _ hG =>
    rw [iUnion_inter]
    exact MeasurableSet.iUnion hG

/-- The time truncation of a predictable integrand is product measurable
with respect to the filtration at the truncation time. -/
theorem PredictableL2.restrictTime_measurable_prod {F : StochasticBasis Ω P}
    (g : PredictableL2 F) (t : ℝ) :
    Measurable[(F.filtration t).prod inferInstance] (g.restrictTime t).val := by
  intro S hS
  let v := g.val
  have hpre := F.measurableSet_inter_timeCut t (g.predictable hS)
  letI : MeasurableSpace Ω := F.filtration t
  let K := timeCut Ω t
  have hc : MeasurableSet K :=
    MeasurableSet.univ.prod (measurableSet_Ioc.prod MeasurableSet.univ)
  change MeasurableSet ((K.indicator v) ⁻¹' S)
  by_cases hzero : (0 : ℝ) ∈ S
  · have he : (K.indicator v) ⁻¹' S = (v ⁻¹' S ∩ K) ∪ Kᶜ := by
      ext z
      by_cases hz : z ∈ K <;> simp [Set.indicator, hz, hzero]
    rw [he]
    exact hpre.union hc.compl
  · have he : (K.indicator v) ⁻¹' S = v ⁻¹' S ∩ K := by
      ext z
      by_cases hz : z ∈ K <;> simp [Set.indicator, hz, hzero]
    rw [he]
    exact hpre

variable {F : StochasticBasis Ω P}

/-- The time integral of the pointwise product of the noise integrands,
with space integrated against Lebesgue measure. -/
noncomputable def PredictableL2.crossEnergy (g h : PredictableL2 F) (t : ℝ) :
    Ω → ℝ :=
  fun ω => ∫ z, (g.restrictTime t).val (ω, z) * (h.restrictTime t).val (ω, z) ∂intensity

theorem PredictableL2.measurable_crossEnergy (g h : PredictableL2 F) (t : ℝ) :
    Measurable[F.filtration t] (g.crossEnergy h t) := by
  have hprod := (g.restrictTime_measurable_prod t).mul (h.restrictTime_measurable_prod t)
  letI : MeasurableSpace Ω := F.filtration t
  exact hprod.stronglyMeasurable.integral_prod_right'.measurable

theorem PredictableL2.integrable_crossEnergy [IsProbabilityMeasure P]
    (g h : PredictableL2 F) (t : ℝ) : Integrable (g.crossEnergy h t) P :=
  ((g.restrictTime t).squareIntegrable.integrable_mul
    (h.restrictTime t).squareIntegrable).integral_prod_left

/-- The cross-energy increment on a past event is the space-time integral
of the product of the two integrands over that event and the elapsed interval. -/
theorem PredictableL2.setIntegral_crossEnergy_sub [IsProbabilityMeasure P]
    (g h : PredictableL2 F) (A : Set Ω) (hA : MeasurableSet A)
    {s t : ℝ} (hst : s ≤ t) :
    (∫ ω in A, g.crossEnergy h t ω - g.crossEnergy h s ω ∂P) =
      ∫ z in (futureEvent A s ∩ timeCut Ω t), g.val z * h.val z ∂noiseProductMeasure P := by
  let f (r : ℝ) (z : Ω × SpaceTime) :=
    (g.restrictTime r).val z * (h.restrictTime r).val z
  have hfi (r : ℝ) : Integrable (f r) (noiseProductMeasure P) :=
    (g.restrictTime r).squareIntegrable.integrable_mul (h.restrictTime r).squareIntegrable
  have hFubini (r : ℝ) : (∫ z in A ×ˢ (univ : Set SpaceTime), f r z ∂noiseProductMeasure P) =
      ∫ ω in A, g.crossEnergy h r ω ∂P := by
    change _ = _
    simpa only [crossEnergy, f, setIntegral_univ, noiseProductMeasure] using
      (setIntegral_prod (f r) (s := A) (t := (univ : Set SpaceTime)) (hfi r).integrableOn)
  have hsub : timeCut Ω s ⊆ timeCut Ω t :=
    fun _ hz => ⟨hz.1, ⟨hz.2.1.1, hz.2.1.2.trans hst⟩, hz.2.2⟩
  have hm : MeasurableSet (futureEvent A s ∩ timeCut Ω t) :=
    ((hA.prod (measurableSet_Ioi.prod MeasurableSet.univ)).inter
    (F.predictable_le _ (F.predictable_timeCut t)))
  rw [integral_sub (g.integrable_crossEnergy h t).integrableOn
    (g.integrable_crossEnergy h s).integrableOn, ← hFubini, ← hFubini,
    ← integral_sub (hfi t).integrableOn (hfi s).integrableOn,
    ← integral_indicator (hA.prod MeasurableSet.univ), ← integral_indicator hm]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hmem : z ∈ futureEvent A s ∩ timeCut Ω t ↔
      z.1 ∈ A ∧ z ∈ timeCut Ω t ∧ z ∉ timeCut Ω s := by
    constructor
    · intro hz
      exact ⟨hz.1.1, hz.2, fun hzs => (not_lt_of_ge hzs.2.1.2) hz.1.2.1⟩
    · rintro ⟨hA', hT, hS⟩
      have hst' : s < z.2.1 := lt_of_not_ge fun hz =>
        hS ⟨mem_univ _, ⟨hT.2.1.1, hz⟩, mem_univ _⟩
      exact ⟨⟨hA', hst', mem_univ _⟩, hT⟩
  change (A ×ˢ (univ : Set SpaceTime)).indicator (fun z => f t z - f s z) z =
    (futureEvent A s ∩ timeCut Ω t).indicator (fun z => g.val z * h.val z) z
  by_cases hzA : z.1 ∈ A
  · by_cases hzS : z ∈ timeCut Ω s
    · have hzT := hsub hzS
      simp [Set.indicator, mem_prod, hzA, hzS, hzT, hmem, f,
        PredictableL2.restrictTime, PredictableL2.restrict]
    · by_cases hzT : z ∈ timeCut Ω t <;>
        simp [Set.indicator, mem_prod, hzA, hzS, hzT, hmem, f,
          PredictableL2.restrictTime, PredictableL2.restrict]
  · simp [Set.indicator, mem_prod, hzA, hmem]

variable [IsProbabilityMeasure P]

theorem WhiteNoise.memLp_walshProcess (W : WhiteNoise F) (g : PredictableL2 F) (t : ℝ) :
    MemLp (W.walshProcess g t) 2 P :=
  MemLp.ae_eq (W.walshProcess_ae_eq g t).symm (Lp.memLp _)

private theorem WhiteNoise.setIntegral_past_mul_increment (W : WhiteNoise F)
    (g : PredictableL2 F) {s t : ℝ} (hst : s ≤ t)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hXp : MemLp X 2 P)
    (A : Set Ω) (hA : MeasurableSet[F.filtration s] A) :
    (∫ ω in A, X ω * (W.walshProcess g t ω - W.walshProcess g s ω) ∂P) = 0 := by
  let Y : Ω → ℝ := W.walshProcess g t - W.walshProcess g s
  let Z := A.indicator X
  have hAm := F.filtration.le _ _ hA
  have hStd := (W.memLp_walshProcess g t).sub (W.memLp_walshProcess g s)
  have hi := hStd.integrable (by norm_num)
  have hmean : P[Y | F.filtration s] =ᵐ[P] 0 := by
    refine (condExp_sub ((W.memLp_walshProcess g t).integrable (by norm_num))
      ((W.memLp_walshProcess g s).integrable (by norm_num)) _).trans ?_
    filter_upwards [(W.walshProcess_martingale g).2 s t hst,
      (W.walshProcess_martingale g).2 s s le_rfl] with ω ht hs
    change _ - _ = (0 : ℝ)
    rw [ht, hs, sub_self]
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (hX.indicator hA).stronglyMeasurable ((hXp.indicator hAm).integrable_mul hStd) hi
  have hzero : P[Z * Y | F.filtration s] =ᵐ[P] 0 := by
    filter_upwards [hpull, hmean] with ω hω hω'
    change P[Z * Y | F.filtration s] ω = Z ω * P[Y | F.filtration s] ω at hω
    change P[Y | F.filtration s] ω = 0 at hω'
    rw [hω, hω', mul_zero]
    rfl
  have hInt : (∫ ω, (Z * Y) ω ∂P) = 0 := by
    rw [← integral_condExp (F.filtration.le s), integral_congr_ae hzero]
    simp
  rw [← integral_indicator hAm]
  convert hInt using 1
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  change A.indicator (fun ω => X ω * Y ω) ω = Z ω * Y ω
  by_cases hω : ω ∈ A <;> simp [Set.indicator, Z, hω]

/-- The product of two Walsh martingales compensated by their cross-energy. -/
noncomputable def WhiteNoise.crossCompensated (W : WhiteNoise F)
    (g h : PredictableL2 F) (t : ℝ) (ω : Ω) : ℝ :=
  W.walshProcess g t ω * W.walshProcess h t ω - g.crossEnergy h t ω

theorem WhiteNoise.integrable_crossCompensated (W : WhiteNoise F)
    (g h : PredictableL2 F) (t : ℝ) : Integrable (W.crossCompensated g h t) P :=
  ((W.memLp_walshProcess g t).integrable_mul (W.memLp_walshProcess h t)).sub
    (g.integrable_crossEnergy h t)

private theorem WhiteNoise.setIntegral_sub_mul_walshProcess (W : WhiteNoise F)
    (g h : PredictableL2 F) {s t : ℝ} (hst : s ≤ t)
    (A : Set Ω) (hA : MeasurableSet[F.filtration s] A) :
    (∫ ω in A, W.walshProcess g t ω * W.walshProcess h t ω -
        W.walshProcess g s ω * W.walshProcess h s ω ∂P) =
      ∫ ω in A, (W.walshProcess g t ω - W.walshProcess g s ω) *
        (W.walshProcess h t ω - W.walshProcess h s ω) ∂P := by
  let f₁ : Ω → ℝ := fun ω => (W.walshProcess g t ω - W.walshProcess g s ω) *
    (W.walshProcess h t ω - W.walshProcess h s ω)
  let f₂ : Ω → ℝ := fun ω => W.walshProcess g s ω *
    (W.walshProcess h t ω - W.walshProcess h s ω)
  let f₃ : Ω → ℝ := fun ω => W.walshProcess h s ω *
    (W.walshProcess g t ω - W.walshProcess g s ω)
  have hfi : IntegrableOn f₁ A P :=
    (((W.memLp_walshProcess g t).sub (W.memLp_walshProcess g s)).integrable_mul
      ((W.memLp_walshProcess h t).sub (W.memLp_walshProcess h s))).integrableOn
  have hf₂ : IntegrableOn f₂ A P :=
    ((W.memLp_walshProcess g s).integrable_mul
      ((W.memLp_walshProcess h t).sub (W.memLp_walshProcess h s))).integrableOn
  have hf₃ : IntegrableOn f₃ A P :=
    ((W.memLp_walshProcess h s).integrable_mul
      ((W.memLp_walshProcess g t).sub (W.memLp_walshProcess g s))).integrableOn
  have hz₂ : (∫ ω in A, f₂ ω ∂P) = 0 :=
    W.setIntegral_past_mul_increment h hst ((W.walshProcess_martingale g).1 s).measurable
      (W.memLp_walshProcess g s) A hA
  have hz₃ : (∫ ω in A, f₃ ω ∂P) = 0 :=
    W.setIntegral_past_mul_increment g hst ((W.walshProcess_martingale h).1 s).measurable
      (W.memLp_walshProcess h s) A hA
  calc
    _ = ∫ ω in A, (f₁ + f₂) ω + f₃ ω ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by simp only [Pi.add_apply, f₁, f₂, f₃]; ring
    _ = _ := by
      rw [integral_add (hfi.add hf₂) hf₃]
      simp only [Pi.add_apply]
      rw [integral_add hfi hf₂, hz₂, hz₃, add_zero, add_zero]

/-- The energy-compensated product has the martingale conditional-expectation
identity at nonnegative times. -/
theorem WhiteNoise.condExp_crossCompensated (W : WhiteNoise F) (g h : PredictableL2 F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[W.crossCompensated g h t | F.filtration s] =ᵐ[P] W.crossCompensated g h s := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.filtration.le s)
    (W.integrable_crossCompensated g h t) (fun _ _ _ => (W.integrable_crossCompensated g h s).integrableOn)
    ?_ ?_
  · intro A hA _
    have hP := W.setIntegral_sub_mul_walshProcess g h hst A hA
    have hQ := W.setIntegral_mul_walsh_increment g h A hs hst hA
    have hE := g.setIntegral_crossEnergy_sub h A (F.filtration.le _ _ hA) hst
    have hint (r : ℝ) : Integrable (fun ω => W.walshProcess g r ω * W.walshProcess h r ω) P :=
      (W.memLp_walshProcess g r).integrable_mul (W.memLp_walshProcess h r)
    rw [integral_sub (hint t).integrableOn (hint s).integrableOn, hQ] at hP
    rw [integral_sub (g.integrable_crossEnergy h t).integrableOn
      (g.integrable_crossEnergy h s).integrableOn] at hE
    unfold WhiteNoise.crossCompensated
    rw [integral_sub (hint s).integrableOn (g.integrable_crossEnergy h s).integrableOn,
      integral_sub (hint t).integrableOn (g.integrable_crossEnergy h t).integrableOn]
    linarith
  · exact (((W.walshProcess_martingale g).1 s).mul
      ((W.walshProcess_martingale h).1 s)).sub
      (g.measurable_crossEnergy h s).stronglyMeasurable |>.aestronglyMeasurable

/-- The restriction of the filtration to nonnegative time. -/
def StochasticBasis.nonnegativeFiltration (F : StochasticBasis Ω P) : Filtration ℝ≥0 m :=
  { seq := fun t => F.filtration (t : ℝ)
    mono' := fun _ _ h => F.filtration.mono (by exact_mod_cast h)
    le' := fun t => F.filtration.le (t : ℝ) }

theorem WhiteNoise.crossCompensated_martingale (W : WhiteNoise F) (g h : PredictableL2 F) :
    Martingale (fun t : ℝ≥0 => W.crossCompensated g h t) F.nonnegativeFiltration P := by
  constructor
  · intro t
    exact (((W.walshProcess_martingale g).1 (t : ℝ)).mul
      ((W.walshProcess_martingale h).1 (t : ℝ))).sub
      (g.measurable_crossEnergy h (t : ℝ)).stronglyMeasurable
  · intro s t hst
    exact W.condExp_crossCompensated g h s.property hst

/-- The cross-energy has continuous time paths on an event of full
probability. -/
theorem PredictableL2.continuous_crossEnergy_ae (g h : PredictableL2 F) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ => g.crossEnergy h t ω) := by
  have hFull := g.squareIntegrable.integrable_mul h.squareIntegrable
  filter_upwards [hFull.prod_right_ae] with ω hω
  let H : SpaceTime → ℝ := fun z => g.val (ω, z) * h.val (ω, z)
  let C (t : ℝ) : SpaceTime → ℝ := (Ioc 0 t ×ˢ (univ : Set ℝ)).indicator H
  have hInt : Integrable H intensity := hω
  have hMeas : Measurable H :=
    (((g.predictable.mono F.predictable_le le_rfl).mul
      (h.predictable.mono F.predictable_le le_rfl)).comp measurable_prodMk_left)
  have hEq : (fun t => g.crossEnergy h t ω) = fun t => ∫ z, C t z ∂intensity := by
    funext t
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    change (timeCut Ω t).indicator g.val (ω, z) *
      (timeCut Ω t).indicator h.val (ω, z) = C t z
    by_cases hz : z ∈ Ioc 0 t ×ˢ (univ : Set ℝ) <;>
      simp [C, H, timeCut, Set.indicator, hz]
  rw [hEq]
  apply continuous_iff_continuousAt.2
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖H z‖)
  · exact Eventually.of_forall fun r =>
      (hMeas.indicator (measurableSet_Ioc.prod MeasurableSet.univ)).aestronglyMeasurable
  · refine Eventually.of_forall fun r => ae_of_all _ fun z => ?_
    by_cases hz : z ∈ Ioc 0 r ×ˢ (univ : Set ℝ) <;> simp [C, hz]
  · exact hInt.norm
  · have hne : ∀ᵐ z ∂intensity, z.1 ≠ t := by
      rw [ae_iff]
      have hset : {z : SpaceTime | ¬z.1 ≠ t} = {t} ×ˢ (univ : Set ℝ) := by
        ext z
        simp
      rw [hset]
      apply le_antisymm _ bot_le
      calc
        _ ≤ (volume : Measure SpaceTime) ({t} ×ˢ (univ : Set ℝ)) := Measure.restrict_le_self _
        _ = 0 := by
          change ((volume : Measure ℝ).prod volume) ({t} ×ˢ (univ : Set ℝ)) = 0
          simp [Measure.prod_prod]
    filter_upwards [hne] with z hz
    have hevent : (fun r => C r z) =ᶠ[𝓝 t] (fun _ => C t z) := by
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · filter_upwards [Ioi_mem_nhds hlt] with r hr
        change z.1 < r at hr
        simp [C, Set.indicator, hlt.le, hr.le]
      · filter_upwards [Iio_mem_nhds hgt] with r hr
        change r < z.1 at hr
        simp [C, not_le.mpr hgt, not_le.mpr hr]
    exact tendsto_const_nhds.congr' hevent.symm

end SBM
