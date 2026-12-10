import SBM.RegularizedReplayConditionalSmooth
import SBM.CriticalIntervalApproximation
import SBM.CriticalWeightedPairingLimit
import SBM.CriticalPhysicalAbsorption

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1800000 in
/-- The conditioned weighted frozen replay estimate on a centered physical
interval, with both pairings passed from smooth terminal data. -/
theorem RegularizedReplayState.exists_frozen_critical_physical_interval
    {η a H A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a < H)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 H → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 H → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a H, ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {w : Ω → ℝ} {R mass₀ z : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 ≤ z)
    (hw : StronglyMeasurable[F.filtration a] w) (hR : 0 ≤ R)
    (hw₀ : ∀ ω, 0 ≤ w ω) (hwB : ∀ ω, w ω ≤ R)
    (hMass₀ : ∀ᵐ ω ∂P[|E], (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P[|E], w ω * (∫ x, U.field ω a x - V.field ω a x) ≤ z)
    {m q : ℝ} (hm : 0 < m) (hq : 0 < q) (center : ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1) :
    let S := H - a
    let χ := (Icc (center - Real.sqrt m) (center + Real.sqrt m)).indicator (fun _ => q / m)
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧
      (∀ s ∈ Icc 0 H, ∀ x, G (s, x) ∈ Icc 0 (q / m) ∧ G (s, x) = quadraticAbsorptionMap χ G 0 s x) ∧
      (∀ s ∈ Icc (m / 2) m, ∀ x,
        G (s, x) ≤ ((2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) / m) *
          Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt m) ^ 2)) ∧
      (∫ ω, Real.exp (-(∫ x, G (S, x) * V.field ω a x)) *
        (w ω * ∫ x, heatFlow φ S x * (U.field ω a x - V.field ω a x)) ∂P[|E]) / (1 + (q / m) * S / 2) -
          (Real.sqrt η * ((q / m) * Real.sqrt (2 * q / Real.sqrt m)) * z) * S ≤
        ∫ ω, Real.exp (-(∫ x, χ x * V.field ω H x)) *
          (w ω * ∫ x, φ x * (U.field ω H x - V.field ω H x)) ∂P[|E] := by
  intro S χ
  let Q := P[|E]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  have hwm : Measurable w := hw.measurable.mono (F.filtration.le a) le_rfl
  have hwN (ω : Ω) : ‖w ω‖ ≤ R := (Real.norm_of_nonneg (hw₀ ω)).trans_le (hwB ω)
  have hS : 0 < S := sub_pos.mpr haH
  have hSH : S ≤ H := sub_le_self _ ha.le
  have hH : 0 < H := ha.trans haH
  have hqm : 0 < q / m := div_pos hq hm
  have hχm : Measurable χ := measurable_const.indicator measurableSet_Icc
  have hχi : Integrable χ :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (C := q / m) measure_Icc_lt_top.ne)
  have hχB (x : ℝ) : χ x ∈ Icc 0 (q / m) := by
    dsimp only [χ]
    by_cases hx : x ∈ Icc (center - Real.sqrt m) (center + Real.sqrt m) <;> simp [hx, hqm.le]
  obtain ⟨G, hGm, hG, hTail⟩ := exists_physical_interval_absorption hm hq center
  obtain ⟨ρ, hρ, hρlim⟩ := exists_physical_interval_smooth_tests hm hq center
  have hApprox (n : ℕ) := U.exists_frozen_critical_smooth_initial_event hη ha haH.le hf hfI hBf
    V hInitU hInitV hSupU hSupV hPosU hPosV hOrd hE hEP hmass₀ hz hqm.le hw hR hw₀ hwB
    hMass₀ hGap₀ (hρ n).1 (hρ n).2.1
    (fun x => ⟨((hρ n).2.2.1 x).1, (((hρ n).2.2.1 x).2).trans (hχB x).2⟩)
    (hρ n).2.2.2 hφ hφI hφ₀ hφ₁
  choose Fρ hFρ hMild hIneq using hApprox
  have hG' (p : ℝ × ℝ) (hp : p ∈ Icc 0 H ×ˢ (univ : Set ℝ)) :
      G p ∈ Icc 0 (q / m) ∧ G p = quadraticAbsorptionMap χ G 0 p.1 p.2 :=
    hG p ⟨hp.1.1, hp.2⟩
  have hLim (x : ℝ) : Tendsto (fun n => Fρ n (S, x)) atTop (𝓝 (G (S, x))) :=
    tendsto_quadraticAbsorption_of_terminal_ae hqm hS hSH ρ χ
      (fun n => (hρ n).1.continuous.measurable) hχm hχi hχB (fun n => (hρ n).2.2.1) hρlim
      Fρ G (fun n => ⟨hFρ n, fun p hp => hMild n p.1 hp.1 p.2⟩) hGm hG' x
  let Y₀ (ω : Ω) := ∫ x, heatFlow φ S x * (U.field ω a x - V.field ω a x)
  let Y₁ (ω : Ω) := ∫ x, φ x * (U.field ω H x - V.field ω H x)
  have hmi (t : ℝ) (ht : t ∈ Icc a H) :
      Integrable (fun p : Ω × ℝ => U.field p.1 t p.2) (P.prod volume) ∧
      Integrable (fun p : Ω × ℝ => V.field p.1 t p.2) (P.prod volume) :=
    ⟨U.integrable_spatial_field hη hf hfI hBf (ha.trans_le ht.1) hSupU
      (fun ω x => hPosU ω t x ⟨ha.trans_le ht.1, ht.2⟩),
      V.integrable_spatial_field hη hf hfI hBf (ha.trans_le ht.1) hSupV
      (fun ω x => hPosV ω t x ⟨ha.trans_le ht.1, ht.2⟩)⟩
  have hUm (t : ℝ) : Measurable (fun p : Ω × ℝ => V.field p.1 t p.2) :=
    (V.field_predictable.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hφB (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)
  have hψm : Measurable (heatFlow φ S) := (measurable_heatFlow_pair hφ.measurable).comp (measurable_const.prodMk measurable_id)
  have hY₀ : Integrable Y₀ P :=
    (((hmi _ ⟨le_rfl, haH.le⟩).1.sub (hmi _ ⟨le_rfl, haH.le⟩).2).bdd_mul
      (hψm.comp measurable_snd).aestronglyMeasurable
      ⟨1, fun p => (Real.norm_eq_abs _).trans_le (abs_heatFlow_le hφ.measurable hφB S p.2)⟩).integral_prod_left
  have hY₁ : Integrable Y₁ P :=
    (((hmi _ ⟨haH.le, le_rfl⟩).1.sub (hmi _ ⟨haH.le, le_rfl⟩).2).bdd_mul
      (hφ.measurable.comp measurable_snd).aestronglyMeasurable
      ⟨1, fun p => (Real.norm_eq_abs _).trans_le (hφB p.2)⟩).integral_prod_left
  have hwY₀ : Integrable (fun ω => w ω * Y₀ ω) Q :=
    (integrable_cond_initial_event hEP hY₀).bdd_mul hwm.aestronglyMeasurable ⟨R, hwN⟩
  have hwY₁ : Integrable (fun ω => w ω * Y₁ ω) Q :=
    (integrable_cond_initial_event hEP hY₁).bdd_mul hwm.aestronglyMeasurable ⟨R, hwN⟩
  have hl₀ := tendsto_critical_weighted_pairing (hUm a)
    (hQP.ae_le (hmi _ ⟨le_rfl, haH.le⟩).2.prod_right_ae)
    (ae_of_all Q fun ω x => hPosV ω a x ⟨ha, haH.le⟩) hwY₀
    (fun n => (hFρ n).comp (measurable_const.prodMk measurable_id))
    (fun n x => (hMild n S ⟨hS.le, hSH⟩ x).1) (ae_of_all _ hLim)
  have hl₁ := tendsto_critical_weighted_pairing (hUm H)
    (hQP.ae_le (hmi _ ⟨haH.le, le_rfl⟩).2.prod_right_ae)
    (ae_of_all Q fun ω x => hPosV ω H x ⟨hH, le_rfl⟩) hwY₁
    (fun n => (hρ n).1.continuous.measurable)
    (fun n x => ⟨((hρ n).2.2.1 x).1, (((hρ n).2.2.1 x).2).trans (hχB x).2⟩) hρlim
  refine ⟨G, hGm, (fun s hs x => hG' (s, x) ⟨hs, mem_univ _⟩), hTail, ?_⟩
  exact le_of_tendsto_of_tendsto ((hl₀.div_const (1 + (q / m) * S / 2)).sub_const _) hl₁
    (Eventually.of_forall hIneq)

end SBM
