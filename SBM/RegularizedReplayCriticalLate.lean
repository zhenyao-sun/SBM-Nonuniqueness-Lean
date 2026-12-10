import SBM.RegularizedReplayCriticalInterval
import SBM.CriticalInitialDensity

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1700000 in
/-- Uniform late weighted lower bound for the actual frozen replay from
a bounded initial Gaussian-weighted lower mass and second moment of the
normalized initial gap. -/
theorem RegularizedReplayState.frozen_critical_late_lower
    {η a H A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hs : H - a ∈ Icc (1 / 2 : ℝ) 1)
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
    {mass₀ z q R Y : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 < z) (hq : 0 < q)
    (hR : 0 < R)
    (hMass₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x - V.field ω a x) = z)
    (hY₀ : ∀ᵐ ω ∂P, (∫ x, Real.exp (-(3 / 16 : ℝ) * x ^ 2) * V.field ω a x) ≤ Y)
    (hMom : ∀ᵐ ω ∂P, Integrable (fun x => x ^ 2 * (U.field ω a x - V.field ω a x)) ∧
      (∫ x, x ^ 2 * (U.field ω a x - V.field ω a x)) ≤ R * z)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1) :
    let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * Y) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
    let χ := (Icc (-1 : ℝ) 1).indicator (fun _ => q)
    c / (1 + q) - Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q)) ≤
      (∫ ω, Real.exp (-(∫ x, χ x * V.field ω H x)) *
        (∫ x, φ x * (U.field ω H x - V.field ω H x)) / z ∂P) := by
  intro c χ
  let S := H - a
  let D := 2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)
  let e := Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q))
  let j := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2
  have hS : 0 < S := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hs.1
  have haH : a < H := sub_pos.mp hS
  have hS' : S ≤ H := sub_le_self _ ha.le
  have hC : 0 ≤ c := by dsimp only [c]; positivity
  have hD : 0 ≤ D := by unfold D intervalAbsorptionBarrierAmplitude; positivity
  obtain ⟨G, hGm, hGB, hTail, hW⟩ := U.exists_frozen_critical_interval hη ha haH hf hfI hBf V
    hInitU hInitV hSupU hSupV hPosU hPosV hOrd hmass₀ hz.le hq hMass₀ (hGap₀.mono fun _ h => h.le)
    hφ hφI hφ₀ hφ₁
  let X (ω : Ω) := ∫ x, G (S, x) * V.field ω a x
  let Z (ω : Ω) := ∫ x, heatFlow φ S x * (U.field ω a x - V.field ω a x)
  have hu := U.integrable_spatial_field hη hf hfI hBf ha hSupU
    (fun ω x => hPosU ω a x ⟨ha, haH.le⟩)
  have hv := V.integrable_spatial_field hη hf hfI hBf ha hSupV
    (fun ω x => hPosV ω a x ⟨ha, haH.le⟩)
  have hψm : Measurable (heatFlow φ S) :=
    (measurable_heatFlow_pair hφ.measurable).comp (measurable_const.prodMk measurable_id)
  have hφb (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)
  have hZi : Integrable Z P :=
    (((hu.sub hv).bdd_mul (hψm.comp measurable_snd).aestronglyMeasurable
      ⟨1, fun p => (Real.norm_eq_abs _).trans_le (abs_heatFlow_le hφ.measurable hφb S p.2)⟩)).integral_prod_left
  have hXm : Measurable X := by
    have hvm : Measurable (fun p : Ω × ℝ => V.field p.1 a p.2) := (V.field_predictable.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hgm : Measurable (fun p : Ω × ℝ => G (S, p.2)) := hGm.comp (measurable_const.prodMk (measurable_snd : Measurable (Prod.snd : Ω × ℝ → ℝ)))
    exact ((hgm.mul hvm).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hX₀ (ω : Ω) : 0 ≤ X ω := integral_nonneg fun x => mul_nonneg
    (hGB S ⟨hS.le, hS'⟩ x).1.1 (hPosV ω a x ⟨ha, haH.le⟩)
  have hXZ : Integrable (fun ω => Real.exp (-X ω) * Z ω) P :=
    hZi.bdd_mul (Real.continuous_exp.measurable.comp hXm.neg).aestronglyMeasurable
      ⟨1, fun ω => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hX₀ ω)))⟩
  have hInit : c * z ≤ ∫ ω, Real.exp (-X ω) * Z ω ∂P := by
    have hi : (∫ ω, c * z ∂P) ≤ ∫ ω, Real.exp (-X ω) * Z ω ∂P := by
      apply integral_mono_ae (integrable_const _) hXZ
      filter_upwards [hu.prod_right_ae, hv.prod_right_ae, hOrd a ⟨le_rfl, haH.le⟩,
        hGap₀, hY₀, hMom] with ω hui hvi ho hm hy hg
      have hGm' : Measurable (fun x => G (S, x)) := hGm.comp (measurable_const.prodMk measurable_id)
      have hV₀ (x : ℝ) : 0 ≤ V.field ω a x := hPosV ω a x ⟨ha, haH.le⟩
      have hXi := hvi.bdd_mul hGm'.aestronglyMeasurable
        ⟨q, fun x => (Real.norm_of_nonneg (hGB S ⟨hS.le, hS'⟩ x).1.1).trans_le
          (hGB S ⟨hS.le, hS'⟩ x).1.2⟩
      have hGa : Integrable (fun x => Real.exp (-(3 / 16 : ℝ) * x ^ 2) * V.field ω a x) :=
        hvi.bdd_mul (by fun_prop) ⟨1, fun x => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))⟩
      have hXB : X ω ≤ D * Y := by
        refine le_trans (b := ∫ x, D * (Real.exp (-(3 / 16 : ℝ) * x ^ 2) * V.field ω a x)) ?_ ?_
        · exact integral_mono hXi (hGa.const_mul D) fun x => by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hTail S hs hS' x) (hV₀ x)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hy hD
      have hdiff : Measurable (fun x => U.field ω a x - V.field ω a x) :=
        ((U.field_predictable.mono F.predictable_le le_rfl).sub
          (V.field_predictable.mono F.predictable_le le_rfl)).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hZZ : j * z ≤ Z ω := (le_div_iff₀ hz).mp
        (criticalWeightedTest_heat_density_lower hφ.measurable (fun x => ⟨hφ₀ x, hφ₁ x⟩) hcore
          hdiff (fun x => sub_nonneg.mpr (ho x)) (hui.sub hvi) hs hR hz hm hg.1 hg.2)
      have hJ : 0 ≤ j * z := by unfold j; positivity
      have he : Real.exp (-D * Y) ≤ Real.exp (-X ω) :=
        Real.exp_le_exp.mpr (by linarith [hXB])
      calc
        c * z = Real.exp (-D * Y) * (j * z) := by unfold c D j; ring
        _ ≤ _ := mul_le_mul he hZZ hJ (Real.exp_pos _).le
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hi
  have hDen : 0 < 1 + q * S / 2 := by positivity
  have hCmp : c / (1 + q) ≤ c / (1 + q * S / 2) :=
    div_le_div_of_nonneg_left hC hDen (by nlinarith [hs.2])
  have hErr : e * S ≤ e := mul_le_of_le_one_right (by unfold e; positivity) hs.2
  have hh : c / (1 + q) - e ≤
      ((∫ ω, Real.exp (-(∫ x, χ x * V.field ω H x)) *
        (∫ x, φ x * (U.field ω H x - V.field ω H x)) ∂P) / z) := by
    apply (le_div_iff₀ hz).2
    calc
      (c / (1 + q) - e) * z ≤ (c / (1 + q * S / 2) - e * S) * z :=
        mul_le_mul_of_nonneg_right (sub_le_sub hCmp hErr) hz.le
      _ = (c * z) / (1 + q * S / 2) - (e * z) * S := by
        rw [sub_mul, div_mul_eq_mul_div]
        ring
      _ ≤ (∫ ω, Real.exp (-X ω) * Z ω ∂P) / (1 + q * S / 2) - (e * z) * S :=
        sub_le_sub_right (div_le_div_of_nonneg_right hInit hDen.le) _
      _ ≤ _ := hW
  simpa only [integral_div, e] using hh

end SBM
