import SBM.RegularizedFrozenBackwardPair
import SBM.FrozenWeightedPairEvolution
import SBM.CriticalWeightedPairRates
import SBM.FrozenConditionalPair
import SBM.FrozenShiftedPairedTests

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1700000 in
/-- The actual ordered pair has the exact conditional Laplace test with
a bounded nonnegative initial multiplier of the backward gap. -/
theorem PrescribedRegularizedMildOn.frozen_pair_laplace_initial_event
    {η a s H T M : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (has : a ≤ s) (hsH : s ≤ H) (hHT : H ≤ T)
    {f ρ : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {p q u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f p u) (V : PrescribedRegularizedMildOn W η T f q v)
    (hp : Measurable[F.predictable] (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2))
    (hq : Measurable[F.predictable] (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2))
    (hpI : Integrable (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2) (P.prod intensity))
    (hqI : Integrable (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreezeP : ∀ ω r x, a < r → p ω r x = 0)
    (hFreezeQ : ∀ ω r x, a < r → q ω r x = 0)
    {G : ℝ × ℝ → ℝ} (h : BackwardAbsorptionLogLaplaceTest ρ G H M)
    {D : ℝ → ℝ} (hD : Integrable D) (hGD : ∀ s ∈ Icc 0 H, ∀ x, G (s, x) ≤ D x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (hOrder : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a (H - a))
      (monotone_frozenSlabTime a (H - a))) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 (H - a), L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    {E₀ : Set Ω} (hE₀ : MeasurableSet[F.filtration a] E₀) (hE₀P : P E₀ ≠ 0)
    {mass₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P[|E₀], L 0 ω ≤ mass₀)
    {θ : Ω → ℝ} {R : ℝ} (hθm : StronglyMeasurable[F.filtration a] θ)
    (hR : 0 ≤ R) (hθ₀ : ∀ ω, 0 ≤ θ ω) (hθB : ∀ ω, θ ω ≤ R) :
    let S := s - a
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    let X (r : ℝ) (ω : Ω) := ∫ x, G (a + r, x) * v ω (a + r) x
    let Y (r : ℝ) (ω : Ω) := ∫ x, ψ (a + r) x * (u ω (a + r) x - v ω (a + r) x)
    let b (r : ℝ) (ω : Ω) := ∫ x, ((1 / 2 : ℝ) * G (a + r, x) ^ 2) * v ω (a + r) x
    let g (ω : Ω) (r x : ℝ) := G (a + r, x) * regularizedCoeff η (v ω (a + r) x)
    let k (ω : Ω) (r x : ℝ) := ψ (a + r) x *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x))
    (∫ ω, Real.exp (-(X S ω + θ ω * Y S ω)) ∂P[|E₀]) =
        (∫ ω, Real.exp (-(X 0 ω + θ ω * Y 0 ω)) ∂P[|E₀]) +
          ∫ r in Ioc 0 S, ∫ ω, Real.exp (-(X r ω + θ ω * Y r ω)) *
            ((∫ x, (g ω r x) ^ 2) / 2 - b r ω + θ ω * (∫ x, g ω r x * k ω r x) +
              θ ω ^ 2 * ((∫ x, (k ω r x) ^ 2) / 2)) ∂P[|E₀] := by
  intro S ψ X Y b g k
  let Q := P[|E₀]
  have hQP : Q ≪ P := cond_absolutelyContinuous
  have haH : a ≤ H := has.trans hsH
  have hS : 0 ≤ S := sub_nonneg.mpr has
  have hH₀ : 0 ≤ H := ha.le.trans haH
  have hEnd : a + S = s := by unfold S; ring
  have hST : S ≤ H - a := sub_le_sub_right hsH a
  have hAdd (r : ℝ) (hr : r ∈ Icc 0 S) : a + r ∈ Icc a H :=
    ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, hEnd, hsH]⟩
  have hInc (r : ℝ) (hr : r ∈ Ioo 0 S) : a + r ∈ Ioo a H :=
    ⟨lt_add_of_pos_right _ hr.1, by linarith [hr.2, hEnd, hsH]⟩
  have hGC : Continuous (fun z : ℝ × ℝ => G (clampTime H z.1, z.2)) :=
    h.spatial.value_continuous.comp_continuous
      (((continuous_clampTime H).comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨clampTime_mem_Icc hH₀ z.1, mem_univ _⟩)
  let G' (s x : ℝ) := G (clampTime H s, x)
  have hG'm : Measurable (fun z : SpaceTime => G' z.1 z.2) := hGC.measurable
  have hG'e (s : ℝ) (hs : s ∈ Icc a H) (x : ℝ) : G' s x = G (s, x) := by
    simp [G', clampTime_eq_self (show s ∈ Icc 0 H from ⟨ha.le.trans hs.1, hs.2⟩)]
  have hG₀ (s : ℝ) (hs : s ∈ Icc a H) (x : ℝ) : 0 ≤ G (s, x) :=
    (h.nonneg_bounded (s, x) ⟨⟨ha.le.trans hs.1, hs.2⟩, mem_univ _⟩).1
  have hGB (s : ℝ) (hs : s ∈ Icc a H) (x : ℝ) : |G (s, x)| ≤ M :=
    (abs_of_nonneg (hG₀ s hs x)).trans_le
      (h.nonneg_bounded (s, x) ⟨⟨ha.le.trans hs.1, hs.2⟩, mem_univ _⟩).2
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hGB a ⟨le_rfl, haH⟩ 0)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hψm : Measurable (fun z : SpaceTime => ψ z.1 z.2) :=
    (measurable_heatFlow_pair hφ.measurable).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hψB (s x : ℝ) : |ψ s x| ≤ B := abs_heatFlow_le hφ.measurable hB _ _
  obtain ⟨J, K, hJ, hK, hPair⟩ := U.exists_frozen_backward_pair hη ha haH hHT hf hfI
    V hp hq hpI hqI hFreezeP hFreezeQ h hD hGD hφ hφI hB
  let α (r : ℝ) (ω : Ω) := J.crossRate J ω (a + r)
  let β (r : ℝ) (ω : Ω) := K.crossRate K ω (a + r)
  let γ (r : ℝ) (ω : Ω) := J.crossRate K ω (a + r)
  let b' (r : ℝ) (ω : Ω) := ∫ x, ((1 / 2 : ℝ) * G' (a + r) x ^ 2) * v ω (a + r) x
  have hb'e (r : ℝ) (hr : r ∈ Icc 0 S) : b' r = b r := by
    funext ω
    simp only [b', b, hG'e (a + r) (hAdd r hr)]
  have hαm : Measurable (uncurry α) :=
    (J.measurable_crossRate J).comp (measurable_snd.prodMk (measurable_const.add measurable_fst))
  have hβm : Measurable (uncurry β) :=
    (K.measurable_crossRate K).comp (measurable_snd.prodMk (measurable_const.add measurable_fst))
  have hγm : Measurable (uncurry γ) :=
    (J.measurable_crossRate K).comp (measurable_snd.prodMk (measurable_const.add measurable_fst))
  have hb'm : Measurable (uncurry b') := by
    have htm : Measurable (fun z : (ℝ × Ω) × ℝ => (a + z.1.1, z.2)) :=
      (measurable_const.add measurable_fst.fst).prodMk measurable_snd
    have hum := (V.predictable.mono F.predictable_le le_rfl).comp (measurable_fst.snd.prodMk htm)
    exact (((((hG'm.comp htm).pow_const 2).const_mul (1 / 2 : ℝ)).mul hum).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have hb'I : Integrable (fun z : Ω × ℝ => b' z.2 z.1)
      (P.prod (volume.restrict (Ioc 0 S))) := by
    let Q (z : SpaceTime) := (1 / 2 : ℝ) * G' z.1 z.2 ^ 2
    have hQD (z : SpaceTime) : |Q z| ≤ (M / 2) * D z.2 := by
      have hr := clampTime_mem_Icc hH₀ z.1
      have hBound := h.nonneg_bounded (clampTime H z.1, z.2) ⟨hr, mem_univ _⟩
      have hGD' := hGD _ hr z.2
      have hc := mul_le_mul hBound.2 hGD' hBound.1 hM₀
      unfold Q G'
      rw [abs_of_nonneg (by positivity), pow_two]
      linarith
    have hI := V.integrable_moving_pairing_prod (t := s) ha.le (hsH.trans hHT) ((hG'm.pow_const 2).const_mul (1 / 2 : ℝ))
      (hD.const_mul (M / 2)) hQD
    let ν := volume.restrict (Ioc a s)
    have hI' := (measurePreserving_prodAssoc P ν (volume : Measure ℝ)).integrable_comp_of_integrable hI
    apply integrable_frozen_shift_test (b := fun r ω => ∫ x, Q (r, x) * v ω r x)
    rw [hEnd]
    exact hI'.integral_prod_left
  have hXm (r : ℝ) (hr : r ∈ Icc 0 S) : Measurable[F.filtration (a + r)] (X r) := by
    have hμ := F.measurable_predictable_section V.predictable (a + r)
    have hGm : Measurable (fun x => G (a + r, x)) := by
      have he : Measurable (G' (a + r)) := hG'm.comp (measurable_const.prodMk measurable_id)
      simpa only [show G' (a + r) = (fun x => G (a + r, x)) from funext (hG'e (a + r) (hAdd r hr))] using he
    letI : MeasurableSpace Ω := F.filtration (a + r)
    exact (((hGm.comp measurable_snd).mul hμ).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hYm (r : ℝ) (hr : r ∈ Icc 0 S) : Measurable[F.filtration (a + r)] (Y r) := by
    have hu := F.measurable_predictable_section U.predictable (a + r)
    have hv := F.measurable_predictable_section V.predictable (a + r)
    have hψ' : Measurable (ψ (a + r)) := hψm.comp (measurable_const.prodMk measurable_id)
    letI : MeasurableSpace Ω := F.filtration (a + r)
    exact (((hψ'.comp measurable_snd).mul (hu.sub hv)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have hX₀ (r : ℝ) (hr : r ∈ Icc 0 S) : ∀ᵐ ω ∂P, 0 ≤ X r ω := by
    filter_upwards [hOrder _ (hAdd r hr)] with ω ho
    exact integral_nonneg (fun x => mul_nonneg (hG₀ _ (hAdd r hr) x) (ho x).1)
  have hY₀ (r : ℝ) (hr : r ∈ Icc 0 S) : ∀ᵐ ω ∂P, 0 ≤ Y r ω := by
    filter_upwards [hOrder _ (hAdd r hr)] with ω ho
    have hψ₀ (x : ℝ) : 0 ≤ ψ (a + r) x := heatFlow_nonneg_of_nonneg hφ₀ _ _
    exact integral_nonneg (fun x => mul_nonneg (hψ₀ x) (sub_nonneg.mpr (ho x).2))
  have hRates (r : ℝ) (hr : r ∈ Ioo 0 S) (ω : Ω) :
      α r ω = (∫ x, (g ω r x) ^ 2) ∧
      β r ω = (∫ x, (k ω r x) ^ 2) ∧
      γ r ω = (∫ x, g ω r x * k ω r x) := by
    have hi := hInc r hr
    have hJV (x : ℝ) : J.val (ω, a + r, x) = g ω r x := by
      rw [hJ, if_pos ⟨hi.1.le, hi.2⟩]
    have hKV (x : ℝ) : K.val (ω, a + r, x) = k ω r x := by
      rw [hK, if_pos ⟨hi.1.le, hi.2⟩]
    simp only [α, β, γ, PredictableL2.crossRate, hJV, hKV, pow_two, and_self]
  have hJ₀ : W.walshProcess J a =ᵐ[P] 0 := by
    filter_upwards [(hPair a ⟨le_rfl, haH⟩).1] with ω hω
    simpa only [sub_self, intervalIntegral.integral_same, add_zero, Pi.zero_apply] using hω.symm
  have hK₀ : W.walshProcess K a =ᵐ[P] 0 := by
    filter_upwards [(hPair a ⟨le_rfl, haH⟩).2] with ω hω
    simpa only [sub_self, Pi.zero_apply] using hω.symm
  have hXe (r : ℝ) (hr : r ∈ Icc 0 S) : ∀ᵐ ω ∂P,
      X r ω = X 0 ω + (W.walshProcess J (a + r) ω - W.walshProcess J a ω) +
        ∫ s in Ioc 0 r, b' s ω := by
    filter_upwards [(hPair (a + r) (hAdd r hr)).1, hJ₀] with ω he hzero
    have hDrift : (∫ s in Ioc 0 r, b' s ω) =
        ∫ s in a..a + r, ∫ x, (1 / 2 : ℝ) * G (s, x) ^ 2 * v ω s x := by
      have he : (∫ s in Ioc 0 r, b' s ω) =
          ∫ s in Ioc 0 r, ∫ x, (1 / 2 : ℝ) * G (a + s, x) ^ 2 * v ω (a + s) x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) r) measurableSet_Ioc] with s hs
        exact congrFun (hb'e s ⟨hs.1.le, hs.2.trans hr.2⟩) ω
      rw [he]
      exact frozen_shift_test_primitive (a := a) hr.1 (fun s => ∫ x, (1 / 2 : ℝ) * G (s, x) ^ 2 * v ω s x)
    rw [hDrift, hzero, Pi.zero_apply, sub_zero]
    unfold X
    rw [add_zero]
    linarith
  have hYe (r : ℝ) (hr : r ∈ Icc 0 S) : ∀ᵐ ω ∂P,
      Y r ω = Y 0 ω + (W.walshProcess K (a + r) ω - W.walshProcess K a ω) := by
    filter_upwards [(hPair (a + r) (hAdd r hr)).2, hK₀] with ω he hzero
    rw [hzero, Pi.zero_apply, sub_zero]
    unfold Y
    rw [add_zero]
    linarith
  let e := 2 * (M ^ 2 + R ^ 2 * B ^ 2)
  let r' (r : ℝ) := min S (max 0 r)
  have hr' (r : ℝ) : r' r ∈ Icc 0 S := ⟨le_min hS (le_max_left _ _), min_le_left _ _⟩
  have hrid (r : ℝ) (hr : r ∈ Icc 0 S) : r' r = r :=
    by simp [r', max_eq_right hr.1, min_eq_right hr.2]
  let E (r : ℝ) (ω : Ω) := e * L (r' r) ω
  let C := ((M + R * B) + e) * mass₀
  have he₀ : 0 ≤ e := by unfold e; positivity
  have hMB : 0 ≤ M + R * B := add_nonneg hM₀ (mul_nonneg hR hB₀)
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hMB he₀) hmass₀
  have hE : Adapted (reindexFiltration F.filtration (frozenSlabTime a S)
      (monotone_frozenSlabTime a S)) E := by
    intro r
    have hClk : frozenSlabTime a (H - a) (r' r) = frozenSlabTime a S r := by
      simp only [frozenSlabTime, max_eq_right (hr' r).1, min_eq_right ((hr' r).2.trans hST), r']
    simpa only [reindexFiltration, hClk] using (hL (r' r)).const_mul e
  have hEc (ω : Ω) : Continuous (fun t => E t ω) :=
    continuous_const.mul ((hLc ω).comp (continuous_const.min (continuous_const.max continuous_id)))
  have hInit : ∀ᵐ ω ∂Q, |X 0 ω + θ ω * Y 0 ω| ≤ C ∧ E 0 ω ≤ C := by
    have h₀ : 0 ∈ Icc 0 S := ⟨le_rfl, hS⟩
    filter_upwards [hL₀, hQP.ae_le (hMass 0 ⟨le_rfl, sub_nonneg.mpr haH⟩),
      hQP.ae_le (hOrder (a + 0) (hAdd 0 h₀)), hQP.ae_le (hSpatial (a + 0) (hAdd 0 h₀)),
      hQP.ae_le (hX₀ 0 h₀), hQP.ae_le (hY₀ 0 h₀)] with ω hl hm ho hi hx hy
    have hMInt : Integrable (fun x => G (a + 0, x) * v ω (a + 0) x) :=
      hi.2.bdd_mul ((h.spatial.slices (a + 0) ⟨ha.le.trans (hAdd 0 h₀).1, (hAdd 0 h₀).2⟩).continuous.measurable.aestronglyMeasurable)
        ⟨M, fun x => (Real.norm_eq_abs _).trans_le (hGB _ (hAdd 0 h₀) x)⟩
    have hψInt : Integrable (fun x => ψ (a + 0) x * (u ω (a + 0) x - v ω (a + 0) x)) :=
      (hi.1.sub hi.2).bdd_mul (hψm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ⟨B, fun x => (Real.norm_eq_abs _).trans_le (hψB _ x)⟩
    have hxB : X 0 ω ≤ M * L 0 ω := by
      rw [hm, ← integral_const_mul]
      exact integral_mono hMInt (hi.1.const_mul _) fun x => mul_le_mul
        ((le_abs_self _).trans (hGB _ (hAdd 0 h₀) x)) (ho x).2 (ho x).1 hM₀
    have hyB : Y 0 ω ≤ B * L 0 ω := by
      rw [hm, ← integral_const_mul]
      exact integral_mono hψInt (hi.1.const_mul _) fun x => mul_le_mul
        ((le_abs_self _).trans (hψB _ x)) (sub_le_self _ (ho x).1) (sub_nonneg.mpr (ho x).2) hB₀
    have hYB : θ ω * Y 0 ω ≤ R * (B * L 0 ω) :=
      mul_le_mul (hθB ω) hyB hy hR
    have hCL : (M + R * B) * L 0 ω ≤ (M + R * B) * mass₀ :=
      mul_le_mul_of_nonneg_left hl hMB
    have heL : e * L 0 ω ≤ e * mass₀ := mul_le_mul_of_nonneg_left hl he₀
    rw [abs_of_nonneg (add_nonneg hx (mul_nonneg (hθ₀ ω) hy))]
    unfold C E
    rw [hrid 0 h₀]
    exact ⟨by nlinarith only [hxB, hYB, hCL, mul_nonneg he₀ hmass₀],
      by nlinarith only [heL, mul_nonneg hMB hmass₀]⟩
  have hCapSlice : ∀ᵐ r ∂volume.restrict (Ioc 0 S), ∀ᵐ ω ∂P,
      |b' r ω| ≤ E r ω ∧ α r ω + 2 * θ ω * γ r ω + θ ω ^ 2 * β r ω ∈ Icc 0 (E r ω) := by
    rw [Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) S) measurableSet_Ioo] with r hr
    have hi := Ioo_subset_Icc_self hr
    have hs := hAdd r hi
    filter_upwards [hOrder _ hs, hSpatial _ hs, hMass r ⟨hi.1, hi.2.trans hST⟩] with ω ho hu hL'
    have hum : Measurable (u ω (a + r)) := (U.predictable.mono F.predictable_le le_rfl).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hvm : Measurable (v ω (a + r)) := (V.predictable.mono F.predictable_le le_rfl).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hGm : Measurable (fun x => G (a + r, x)) :=
      (h.spatial.slices (a + r) ⟨ha.le.trans hs.1, hs.2⟩).continuous.measurable
    have hψ' : Measurable (ψ (a + r)) := hψm.comp (measurable_const.prodMk measurable_id)
    have hRate := critical_weighted_pair_rate_bounds (θ := θ ω) hη hum hvm hGm hψ' hu.1 hu.2
      (fun x => (ho x).1) (fun x => (ho x).2) (hGB _ hs) (hψB _)
    have he := hRates r hr ω
    rw [hb'e r hi, he.1, he.2.1, he.2.2]
    unfold E
    rw [hrid r hi, hL']
    have hMassNonneg : 0 ≤ ∫ x, u ω (a + r) x :=
      integral_nonneg fun x => (ho x).1.trans (ho x).2
    have hθ₂ : θ ω ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hθ₀ ω) (hθB ω) 2
    have hscale : 2 * (M ^ 2 + (θ ω) ^ 2 * B ^ 2) ≤ e := by
      unfold e
      gcongr
    have hbound := mul_le_mul_of_nonneg_right hscale hMassNonneg
    refine ⟨?_, ?_, ?_⟩
    · simpa only [b, g, k, pow_two] using hRate.1.trans hbound
    · simpa only [g, k, pow_two] using hRate.2.1
    · simpa only [b, g, k, pow_two] using hRate.2.2.trans hbound
  have hCap : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 S),
      |b' r ω| ≤ E r ω ∧ α r ω + 2 * θ ω * γ r ω + θ ω ^ 2 * β r ω ∈ Icc 0 (E r ω) := by
    have hmL := measurable_uncurry_of_continuous_of_measurable hLc
      (fun s => (hL s).measurable.mono (F.filtration.le _) le_rfl)
    have hmE : Measurable (uncurry E) :=
      (hmL.comp (((measurable_const.min (measurable_const.max measurable_fst))).prodMk measurable_snd)).const_mul e
    have hmθ := (hθm.measurable.mono (F.filtration.le a) le_rfl).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × Ω → Ω))
    have hmV := (hαm.add ((hmθ.const_mul 2).mul hγm)).add ((hmθ.pow_const 2).mul hβm)
    have hSet : MeasurableSet {z : ℝ × Ω |
        |b' z.1 z.2| ≤ E z.1 z.2 ∧
          α z.1 z.2 + 2 * θ z.2 * γ z.1 z.2 + θ z.2 ^ 2 * β z.1 z.2 ∈ Icc 0 (E z.1 z.2)} :=
      (measurableSet_le hb'm.abs hmE).inter
        ((measurableSet_le measurable_const hmV).inter (measurableSet_le hmV hmE))
    have hProd := (Measure.ae_prod_iff_ae_ae hSet).mpr hCapSlice
    have hSwap : MeasurePreserving Prod.swap (P.prod (volume.restrict (Ioc 0 S)))
        ((volume.restrict (Ioc 0 S)).prod P) := Measure.measurePreserving_swap
    exact Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hProd)
  let F' := reindexFiltration F.filtration (frozenSlabTime a S) (monotone_frozenSlabTime a S)
  have hAfter (t : ℝ) : a ≤ frozenSlabTime a S t :=
    le_add_of_nonneg_right (le_min hS (le_max_left _ _))
  have hStart (t : ℝ) : F' 0 ≤ F' t := by
    change F.filtration (frozenSlabTime a S 0) ≤ F.filtration (frozenSlabTime a S t)
    rw [show frozenSlabTime a S 0 = a by simp [frozenSlabTime, min_eq_right hS]]
    exact F.filtration.mono (hAfter t)
  obtain ⟨X', Y', M', N', A', B', C', hXa, hYa, hM', hN', hA', hB', hC',
    hXc, hYc, hMc, hNc, hAc, hBc, hCc, hM₀', hX', hY', hPath⟩ :=
    W.exists_frozen_shifted_paired_tests ha.le hS J K X Y b' hXm hYm hb'I hXe hYe
  have hθa (t : ℝ) : StronglyMeasurable[F' t] θ := hθm.mono (F.filtration.mono (hAfter t))
  have hPairEq (t : ℝ) (ht : t ∈ Icc 0 S) : ∀ᵐ ω ∂Q, X' t ω + θ ω * Y' t ω = X t ω + θ ω * Y t ω := by
    filter_upwards [cond_absolutelyContinuous.ae_le (hX' t ht), cond_absolutelyContinuous.ae_le (hY' t ht)]
      with ω h₁ h₂
    rw [h₁, h₂]
  have hInit' : ∀ᵐ ω ∂Q, |X' 0 ω + θ ω * Y' 0 ω| ≤ C ∧ E 0 ω ≤ C := by
    filter_upwards [hPairEq 0 ⟨le_rfl, hS⟩, hInit] with ω he hi
    simpa only [he] using hi
  have hPos (t : ℝ) (ht : t ∈ Icc 0 S) : ∀ᵐ ω ∂Q, 0 ≤ X' t ω + θ ω * Y' t ω := by
    filter_upwards [hPairEq t ht, cond_absolutelyContinuous.ae_le (hX₀ t ht),
      cond_absolutelyContinuous.ae_le (hY₀ t ht)] with ω he hx hy
    rw [he]
    exact add_nonneg hx (mul_nonneg (hθ₀ ω) hy)
  have hTmp := expected_pair_exp_neg_of_initial_event hS hC hE₀P (frozenSlab_initial_event hS hE₀)
    hStart θ hθa (fun ω => (abs_of_nonneg (hθ₀ ω)).trans_le (hθB ω))
    X' Y' M' N' A' B' C' E b' α β γ hXa hYa hE hM' hN' hA' hB' hC'
    hXc hYc hMc hNc hAc hBc hCc hEc hM₀' hb'm hαm hβm hγm hb'I
    (J.integrable_frozen_shift_crossRate J ha.le)
    (K.integrable_frozen_shift_crossRate K ha.le) (J.integrable_frozen_shift_crossRate K ha.le)
    hPath hInit' hCap hPos
  dsimp only at hTmp
  have hEndExp (t : ℝ) (ht : t ∈ Icc 0 S) :
      (∫ ω, Real.exp (-(X' t ω + θ ω * Y' t ω)) ∂Q) =
        ∫ ω, Real.exp (-(X t ω + θ ω * Y t ω)) ∂Q :=
    integral_congr_ae ((hPairEq t ht).mono fun ω hw => by simp only [hw])
  have hExp := hTmp
  rw [hEndExp S ⟨hS, le_rfl⟩, hEndExp 0 ⟨le_rfl, hS⟩] at hExp
  rw [hExp, Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc.symm]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) S) measurableSet_Ioo] with r hr
  apply integral_congr_ae
  filter_upwards [hPairEq r (Ioo_subset_Icc_self hr)] with ω heq
  have he := hRates r hr ω
  rw [heq]
  simp only [he.1, he.2.1, he.2.2, hb'e r (Ioo_subset_Icc_self hr)]
  ring


set_option maxHeartbeats 1700000 in
/-- The scalar Laplace identity for the actual ordered regularized pair.
The envelope comes from its continuous total mass. Only the mass at
the left endpoint is required to have a deterministic upper bound. -/
theorem PrescribedRegularizedMildOn.frozen_pair_laplace
    {η a s H T M : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (has : a ≤ s) (hsH : s ≤ H) (hHT : H ≤ T)
    {f ρ : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {p q u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f p u) (V : PrescribedRegularizedMildOn W η T f q v)
    (hp : Measurable[F.predictable] (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2))
    (hq : Measurable[F.predictable] (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2))
    (hpI : Integrable (fun z : Ω × SpaceTime => p z.1 z.2.1 z.2.2) (P.prod intensity))
    (hqI : Integrable (fun z : Ω × SpaceTime => q z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreezeP : ∀ ω r x, a < r → p ω r x = 0)
    (hFreezeQ : ∀ ω r x, a < r → q ω r x = 0)
    {G : ℝ × ℝ → ℝ} (h : BackwardAbsorptionLogLaplaceTest ρ G H M)
    {D : ℝ → ℝ} (hD : Integrable D) (hGD : ∀ s ∈ Icc 0 H, ∀ x, G (s, x) ≤ D x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    (hOrder : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a (H - a))
      (monotone_frozenSlabTime a (H - a))) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 (H - a), L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    {mass₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P, L 0 ω ≤ mass₀) :
    let S := s - a
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    let X (r : ℝ) (ω : Ω) := ∫ x, G (a + r, x) * v ω (a + r) x
    let Y (r : ℝ) (ω : Ω) := ∫ x, ψ (a + r) x * (u ω (a + r) x - v ω (a + r) x)
    let b (r : ℝ) (ω : Ω) := ∫ x, ((1 / 2 : ℝ) * G (a + r, x) ^ 2) * v ω (a + r) x
    let g (ω : Ω) (r x : ℝ) := G (a + r, x) * regularizedCoeff η (v ω (a + r) x)
    let k (ω : Ω) (r x : ℝ) := ψ (a + r) x *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x))
    ∀ θ ≥ 0,
      (∫ ω, Real.exp (-(X S ω + θ * Y S ω)) ∂P) =
        (∫ ω, Real.exp (-(X 0 ω + θ * Y 0 ω)) ∂P) +
          ∫ r in Ioc 0 S, ∫ ω, Real.exp (-(X r ω + θ * Y r ω)) *
            ((∫ x, (g ω r x) ^ 2) / 2 - b r ω + θ * (∫ x, g ω r x * k ω r x) +
              θ ^ 2 * ((∫ x, (k ω r x) ^ 2) / 2)) ∂P := by
  intro S ψ X Y b g k θ hθ
  have h₁ := U.frozen_pair_laplace_initial_event hη ha has hsH hHT hf hfI V hp hq hpI hqI
    hFreezeP hFreezeQ h hD hGD hφ hφI hφ₀ hB hOrder hSpatial L hL hLc hMass
    (E₀ := univ) MeasurableSet.univ (by simp) hmass₀ (by simpa only [cond_univ] using hL₀)
    (θ := fun _ => θ) stronglyMeasurable_const hθ (fun _ => hθ) (fun _ => le_rfl)
  simpa only [cond_univ] using h₁


end SBM
