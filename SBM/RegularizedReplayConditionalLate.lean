import SBM.RegularizedReplayConditionalInterval
import SBM.CriticalInitialDensity
import SBM.CriticalParabolicHeat

open MeasureTheory ProbabilityTheory Set
open SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2000000 in
/-- The actual conditioned late weighted lower bound on a physical slab.
The initial gap is randomly normalized and its spatial second moment is
measured on the unit parabolic scale. -/
theorem RegularizedReplayState.frozen_conditional_critical_late_lower
    {η a H A : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    {m : ℝ} (hm : 0 < m) (hs : H - a ∈ Icc (m / 2) m) (center : ℝ)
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
    {w : Ω → ℝ} {B mass₀ q R Y : ℝ} (hmass₀ : 0 ≤ mass₀) (hq : 0 < q) (hR : 0 < R)
    (hw : StronglyMeasurable[F.filtration a] w) (hB : 0 ≤ B)
    (hw₀ : ∀ ω, 0 ≤ w ω) (hwB : ∀ ω, w ω ≤ B)
    (hMass₀ : ∀ᵐ ω ∂P[|E], (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P[|E], w ω * (∫ x, U.field ω a x - V.field ω a x) = 1)
    (hY₀ : ∀ᵐ ω ∂P[|E],
      (∫ x, Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt m) ^ 2) *
        V.field ω a x) / m ≤ Y)
    (hMom : ∀ᵐ ω ∂P[|E],
      let g (x : ℝ) := (U.field ω a (center + Real.sqrt m * x) -
        V.field ω a (center + Real.sqrt m * x)) / Real.sqrt m
      Integrable (fun x => x ^ 2 * g x) ∧ (∫ x, x ^ 2 * g x) ≤ R * ∫ x, g x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1) :
    let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * Y) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
    let χ := (Icc (center - Real.sqrt m) (center + Real.sqrt m)).indicator (fun _ => q / m)
    let ψ (x : ℝ) := φ ((x - center) / Real.sqrt m)
    c / (1 + q) - Real.sqrt (η / Real.sqrt m) * (Real.sqrt 2 * (q * Real.sqrt q)) ≤
      ∫ ω, Real.exp (-(∫ x, χ x * V.field ω H x)) *
        (w ω * ∫ x, ψ x * (U.field ω H x - V.field ω H x)) ∂P[|E] := by
  intro c χ ψ
  let Q := P[|E]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  let S := H - a
  let D := 2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)
  let j := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2
  let h := Real.sqrt m
  have hh : 0 < h := Real.sqrt_pos.mpr hm
  have hS : 0 < S := (half_pos hm).trans_le hs.1
  have haH : a < H := sub_pos.mp hS
  have hS' : S ≤ H := sub_le_self _ ha.le
  have ht : S / m ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨(le_div_iff₀ hm).mpr (by linarith [hs.1]), (div_le_one hm).mpr hs.2⟩
  have hC : 0 ≤ c := by dsimp only [c]; positivity
  have hD : 0 ≤ D := by unfold D intervalAbsorptionBarrierAmplitude; positivity
  have hψ : Continuous ψ := hφ.comp ((continuous_id.sub continuous_const).div_const h)
  have hψI : Integrable ψ := by
    have hi := (integrable_comp_mul_left_iff φ (inv_ne_zero hh.ne')).2 hφI
    have ht := hi.comp_add_right (-center)
    simpa [ψ, h, sub_eq_add_neg, div_eq_mul_inv, mul_comm] using ht
  have hψ₀ (x : ℝ) : 0 ≤ ψ x := hφ₀ _
  have hψ₁ (x : ℝ) : ψ x ≤ 1 := hφ₁ _
  have hwm : Measurable w := hw.measurable.mono (F.filtration.le a) le_rfl
  have hwN (ω : Ω) : ‖w ω‖ ≤ B := (Real.norm_of_nonneg (hw₀ ω)).trans_le (hwB ω)
  obtain ⟨G, hGm, hGB, hTail, hW⟩ := U.exists_frozen_critical_physical_interval hη ha haH hf hfI hBf V
    hInitU hInitV hSupU hSupV hPosU hPosV hOrd hE hEP hmass₀ zero_le_one hw hB hw₀ hwB
    hMass₀ (hGap₀.mono fun _ he => he.le) hm hq center hψ hψI hψ₀ hψ₁
  let X (ω : Ω) := ∫ x, G (S, x) * V.field ω a x
  let Z (ω : Ω) := ∫ x, heatFlow ψ S x * (U.field ω a x - V.field ω a x)
  have hu := U.integrable_spatial_field hη hf hfI hBf ha hSupU
    (fun ω x => hPosU ω a x ⟨ha, haH.le⟩)
  have hv := V.integrable_spatial_field hη hf hfI hBf ha hSupV
    (fun ω x => hPosV ω a x ⟨ha, haH.le⟩)
  have hψm : Measurable (heatFlow ψ S) :=
    (measurable_heatFlow_pair hψ.measurable).comp (measurable_const.prodMk measurable_id)
  have hψb (x : ℝ) : |ψ x| ≤ 1 := (abs_of_nonneg (hψ₀ x)).trans_le (hψ₁ x)
  have hZi : Integrable Z P :=
    (((hu.sub hv).bdd_mul (hψm.comp measurable_snd).aestronglyMeasurable
      ⟨1, fun p => (Real.norm_eq_abs _).trans_le (abs_heatFlow_le hψ.measurable hψb S p.2)⟩)).integral_prod_left
  have hXm : Measurable X := by
    have hvm : Measurable (fun p : Ω × ℝ => V.field p.1 a p.2) := (V.field_predictable.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hgm : Measurable (fun p : Ω × ℝ => G (S, p.2)) := hGm.comp (measurable_const.prodMk
      (measurable_snd : Measurable (Prod.snd : Ω × ℝ → ℝ)))
    exact ((hgm.mul hvm).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hX₀ (ω : Ω) : 0 ≤ X ω := integral_nonneg fun x => mul_nonneg
    (hGB S ⟨hS.le, hS'⟩ x).1.1 (hPosV ω a x ⟨ha, haH.le⟩)
  have hXZ : Integrable (fun ω => Real.exp (-X ω) * (w ω * Z ω)) Q :=
    ((integrable_cond_initial_event hEP hZi).bdd_mul hwm.aestronglyMeasurable
      ⟨B, hwN⟩).bdd_mul (Real.continuous_exp.measurable.comp hXm.neg).aestronglyMeasurable
      ⟨1, fun ω => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hX₀ ω)))⟩
  have hInit : c ≤ ∫ ω, Real.exp (-X ω) * (w ω * Z ω) ∂Q := by
    have hi : (∫ ω, c ∂Q) ≤ ∫ ω, Real.exp (-X ω) * (w ω * Z ω) ∂Q := by
      apply integral_mono_ae (integrable_const _) hXZ
      filter_upwards [hQP.ae_le hu.prod_right_ae, hQP.ae_le hv.prod_right_ae,
        hQP.ae_le (hOrd a ⟨le_rfl, haH.le⟩), hGap₀, hY₀, hMom] with ω hui hvi ho hgap hy hmom
      have hGm' : Measurable (fun x => G (S, x)) := hGm.comp (measurable_const.prodMk measurable_id)
      have hV₀ (x : ℝ) : 0 ≤ V.field ω a x := hPosV ω a x ⟨ha, haH.le⟩
      have hXi := hvi.bdd_mul hGm'.aestronglyMeasurable
        ⟨q / m, fun x => (Real.norm_of_nonneg (hGB S ⟨hS.le, hS'⟩ x).1.1).trans_le
          (hGB S ⟨hS.le, hS'⟩ x).1.2⟩
      let l (x : ℝ) := Real.exp (-(3 / 16 : ℝ) * ((x - center) / h) ^ 2)
      have hGa : Integrable (fun x => l x * V.field ω a x) :=
        hvi.bdd_mul (by dsimp [l]; fun_prop) ⟨1, fun x => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((x - center) / h)]))⟩
      have hXB : X ω ≤ D * Y := by
        refine le_trans (b := ∫ x, (D / m) * (l x * V.field ω a x)) ?_ ?_
        · exact integral_mono hXi (hGa.const_mul _) fun x => by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hTail S hs x) (hV₀ x)
        · rw [integral_const_mul, div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hy hD
      let u (p : ℝ × ℝ) := U.field ω p.1 p.2
      let v (p : ℝ × ℝ) := V.field ω p.1 p.2
      let g (x : ℝ) := (u (a, center + h * x) - v (a, center + h * x)) / h
      have hdiff : Measurable (fun x => U.field ω a x - V.field ω a x) :=
        ((U.field_predictable.mono F.predictable_le le_rfl).sub
          (V.field_predictable.mono F.predictable_le le_rfl)).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hgm : Measurable g := (hdiff.comp (by fun_prop)).div_const h
      have hg₀ (x : ℝ) : 0 ≤ g x := div_nonneg (sub_nonneg.mpr (ho _)) hh.le
      have hgi : Integrable g := by
        have hi := (hui.sub hvi).comp_add_left center
        exact ((integrable_comp_mul_left_iff _ hh.ne').2 hi).div_const h
      have hScale (ϕ : ℝ → ℝ) :
          (∫ x, ϕ x * g x) =
            (∫ x, ϕ ((x - center) / h) * (U.field ω a x - V.field ω a x)) / m := by
        simpa only [g, u, v, h, rescaledField, mul_zero, add_zero, ← sub_div] using
          frozen_parabolic_tested_gap hm a center 0 u v ϕ
      have hgmass : (∫ x, g x) = (∫ x, U.field ω a x - V.field ω a x) / m := by
        simpa only [one_mul] using hScale (fun _ => 1)
      have hMassP : 0 < ∫ x, U.field ω a x - V.field ω a x := by
        have hnn : 0 ≤ ∫ x, U.field ω a x - V.field ω a x :=
          integral_nonneg (fun x => sub_nonneg.mpr (ho x))
        refine lt_of_le_of_ne hnn ?_
        intro h0
        rw [← h0, mul_zero] at hgap
        norm_num at hgap
      have hMassG : 0 < ∫ x, g x := hgmass.symm ▸ div_pos hMassP hm
      have hHeat : (∫ x, heatFlow φ (S / m) x * g x) = Z ω / m := by
        rw [hScale]
        congr 1
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change heatFlow φ (S / m) ((x - center) / h) * _ = heatFlow ψ S x * _
          rw [← heatFlow_centered_parabolic_test φ hm S center x]
      have hLower := criticalWeightedTest_heat_density_lower hφ.measurable
        (fun x => ⟨hφ₀ x, hφ₁ x⟩) hcore hgm hg₀ hgi ht hR hMassG rfl hmom.1 hmom.2
      have hZZ : j ≤ w ω * Z ω := by
        have he := (le_div_iff₀ hMassG).mp hLower
        rw [hHeat, hgmass, ← mul_div_assoc] at he
        have hd := (div_le_div_iff_of_pos_right hm).mp he
        calc
          j = w ω * (j * ∫ x, U.field ω a x - V.field ω a x) := by
            rw [← mul_left_comm, hgap, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hd (hw₀ ω)
      have hJ : 0 ≤ j := by unfold j; positivity
      have he : Real.exp (-D * Y) ≤ Real.exp (-X ω) :=
        Real.exp_le_exp.mpr (by linarith [hXB])
      exact mul_le_mul he hZZ hJ (Real.exp_pos _).le
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hi
  have hDen : 0 < 1 + (q / m) * S / 2 := by positivity
  have hCmp : c / (1 + q) ≤ c / (1 + (q / m) * S / 2) := by
    have he : (q / m) * S ≤ q := (mul_le_mul_of_nonneg_left hs.2 (div_nonneg hq.le hm.le)).trans_eq
      (div_mul_cancel₀ q hm.ne')
    exact div_le_div_of_nonneg_left hC hDen (by linarith)
  have hErr : (Real.sqrt η * ((q / m) * Real.sqrt (2 * q / h)) * 1) * S ≤
      Real.sqrt (η / h) * (Real.sqrt 2 * (q * Real.sqrt q)) := by
    calc
      _ ≤ (Real.sqrt η * ((q / m) * Real.sqrt (2 * q / h)) * 1) * m :=
        mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = _ := by
        rw [Real.sqrt_div (by positivity : 0 ≤ 2 * q), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
          Real.sqrt_div hη]
        field_simp
  exact (sub_le_sub hCmp hErr).trans
    ((sub_le_sub_right (div_le_div_of_nonneg_right hInit hDen.le) _).trans hW)

end SBM
