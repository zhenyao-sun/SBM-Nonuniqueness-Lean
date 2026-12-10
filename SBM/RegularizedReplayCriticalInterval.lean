import SBM.RegularizedReplayCriticalSmooth
import SBM.CriticalIntervalApproximation
import SBM.CriticalWeightedPairingLimit
import SBM.IntervalAbsorptionGaussianTail
import SBM.QuadraticAbsorptionGlobal

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1800000 in
/-- The actual weighted frozen replay inequality with interval terminal
data, passed from smooth tests through both spatial pairings. -/
theorem RegularizedReplayState.exists_frozen_critical_interval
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
    {mass₀ z q₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 ≤ z) (hq₀ : 0 < q₀)
    (hMass₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x - V.field ω a x) ≤ z)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1) :
    let S := H - a
    let χ := (Icc (-1 : ℝ) 1).indicator (fun _ => q₀)
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧
      (∀ s ∈ Icc 0 H, ∀ x, G (s, x) ∈ Icc 0 q₀ ∧ G (s, x) = quadraticAbsorptionMap χ G 0 s x) ∧
      (∀ s ∈ Icc (1 / 2 : ℝ) 1, s ≤ H → ∀ x, G (s, x) ≤
        (2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) *
          Real.exp (-(3 / 16 : ℝ) * x ^ 2)) ∧
      (∫ ω, Real.exp (-(∫ x, G (S, x) * V.field ω a x)) *
        (∫ x, heatFlow φ S x * (U.field ω a x - V.field ω a x)) ∂P) / (1 + q₀ * S / 2) -
          (Real.sqrt η * (Real.sqrt 2 * (q₀ * Real.sqrt q₀)) * z) * S ≤
        ∫ ω, Real.exp (-(∫ x, χ x * V.field ω H x)) *
          (∫ x, φ x * (U.field ω H x - V.field ω H x)) ∂P := by
  intro S χ
  have hS : 0 < S := sub_pos.mpr haH
  have hSH : S ≤ H := sub_le_self _ ha.le
  have hH : 0 < H := ha.trans haH
  have hχm : Measurable χ := measurable_const.indicator measurableSet_Icc
  have hχB (x : ℝ) : χ x ∈ Icc 0 q₀ := by
    change (Icc (-1 : ℝ) 1).indicator (fun _ => q₀) x ∈ Icc 0 q₀
    by_cases h : x ∈ Icc (-1 : ℝ) 1 <;> simp [h, hq₀.le]
  obtain ⟨G, hGm, hG⟩ := exists_quadraticAbsorption_nonneg_global (a := 0) hχm hχB
  obtain ⟨ρ, hρ, hρlim, habsLim⟩ := exists_critical_interval_absorption_approximation hq₀
  have hApprox (n : ℕ) := U.exists_frozen_critical_smooth hη ha haH.le hf hfI hBf V hInitU hInitV
    hSupU hSupV hPosU hPosV hOrd hmass₀ hz hq₀.le hMass₀ hGap₀ (hρ n).1 (hρ n).2.1
    (hρ n).2.2.1 (hρ n).2.2.2 hφ hφI hφ₀ hφ₁
  choose Fρ hFρ hMild hIneq using hApprox
  have hG' (p : ℝ × ℝ) (hp : p ∈ Icc 0 H ×ˢ (univ : Set ℝ)) :
      G p ∈ Icc 0 q₀ ∧ G p = quadraticAbsorptionMap χ G 0 p.1 p.2 :=
    hG p ⟨hp.1.1, hp.2⟩
  have hLim (x : ℝ) : Tendsto (fun n => Fρ n (S, x)) atTop (𝓝 (G (S, x))) :=
    habsLim hS hSH Fρ G (fun n => ⟨hFρ n, fun p hp => hMild n p.1 hp.1 p.2⟩)
      hGm hG' x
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
  have hl₀ := tendsto_critical_weighted_pairing (hUm a)
    (hmi _ ⟨le_rfl, haH.le⟩).2.prod_right_ae
    (ae_of_all _ fun ω x => hPosV ω a x ⟨ha, haH.le⟩) hY₀
    (fun n => (hFρ n).comp (measurable_const.prodMk measurable_id))
    (fun n x => (hMild n S ⟨hS.le, hSH⟩ x).1) (ae_of_all _ hLim)
  have hl₁ := tendsto_critical_weighted_pairing (hUm H)
    (hmi _ ⟨haH.le, le_rfl⟩).2.prod_right_ae
    (ae_of_all _ fun ω x => hPosV ω H x ⟨hH, le_rfl⟩) hY₁
    (fun n => (hρ n).1.continuous.measurable) (fun n => (hρ n).2.2.1) hρlim
  refine ⟨G, hGm, (fun s hs x => hG' (s, x) ⟨hs, mem_univ _⟩), ?_, ?_⟩
  · exact fun s hs hsH x => quadraticAbsorption_indicator_gaussian_tail hq₀ hH.le hGm hG' hs hsH x
  · exact le_of_tendsto_of_tendsto ((hl₀.div_const (1 + q₀ * S / 2)).sub_const _) hl₁
      (Eventually.of_forall hIneq)

end SBM
