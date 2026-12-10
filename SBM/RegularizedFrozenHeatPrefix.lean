import SBM.FrozenHeatPrefixEnergy
import SBM.RegularizedFrozenStoppedIsometry
import SBM.RegularizedFrozenTiltedHeatMean
import SBM.WalshFiniteTests

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2800000 in
/-- The selected frozen lower replay's dyadic heat-test prefix has a
linear second-moment fluctuation after stopping. On paths surviving
the common cutoff, this is a bound on the actual observed prefix. -/
theorem RegularizedReplayState.frozen_heat_prefix
    {η a T Bf A₀ : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f) (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω q y, 0 < q → (q, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → U.control ω q y = 0)
    (hSupV : ∀ ω q y, 0 < q → (q, y) ∉ Ioc 0 a ×ˢ Icc (-A₀) A₀ → V.control ω q y = 0)
    (hPosU : ∀ ω q x, q ∈ Ioc 0 T → 0 ≤ U.field ω q x)
    (hPosV : ∀ ω q x, q ∈ Ioc 0 T → 0 ≤ V.field ω q x)
    (hOrder : ∀ q ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, V.field ω q x ≤ U.field ω q x)
    (k : PredictableL2 F)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (U.field p.1 p.2.1 p.2.2) -
        regularizedCoeff η (V.field p.1 p.2.1 p.2.2))))
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {L : ℝ} (hdL : ∀ ω, ‖d ω‖ ≤ L)
    (hd₀ : ∀ ω, 0 ≤ d ω)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ ω, 0 ≤ D T ω) (hDT₂ : MemLp (D T) 2 P)
    (hMean : (∫ ω, D T ω ∂P) = 1) (hDa : D a =ᵐ[P] fun _ => 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hDnoise : ∀ q ∈ Icc a T, D q =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k q ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    (hDgap : ∀ q ∈ Ioc a T, ∀ᵐ ω ∂P, (d ω ≠ 0 ∨ ω ∈ E) →
      D q ω = d ω * ∫ x, U.field ω q x - V.field ω q x)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτB : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ) (hCap : ∀ ω r, r ∈ Icc a (τ ω) → δ ≤ D r ω)
    (n : ℕ) (t h b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (ht : ∀ j < n, a ≤ t j ∧ t j ≤ T ∧ t j - a ≤ h j)
    (hh : ∀ j < n, 0 < h j) (hb : ∀ j < n, 0 ≤ b j)
    (hRatio : ∀ i < n, ∀ j ≤ i, h i / h j = (1 / 2 : ℝ) ^ (i - j))
    (hφC : ∀ j < n, Continuous (φ j)) (hφI : ∀ j < n, Integrable (φ j))
    (hφ₀ : ∀ j < n, ∀ x, 0 ≤ φ j x) (hφ₁ : ∀ j < n, ∀ x, φ j x ≤ 1) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let Y (i : ℕ) (r : ℝ) (ω : Ω) := ∫ x, heatFlow (φ i) (t i - r) x * V.field ω r x
    (∀ i < n, (∫ ω, Y i a ω ∂Q₀) ≤ h i * b i) →
    ∃ Z : Ω → ℝ, Measurable Z ∧ Integrable (fun ω => Z ω ^ 2) Q₀ ∧
      (∫ ω, Z ω ^ 2 ∂Q₀) ≤ 5 * ∑ i ∈ Finset.range n, (b i + 1 / 2) ∧
      ∀ᵐ ω ∂Q₀, T ≤ τ ω →
        (∑ i ∈ Finset.range n, (h i)⁻¹ * Y i (t i) ω) ≤
          (∑ i ∈ Finset.range n, (h i)⁻¹ * Y i a ω) + (n : ℝ) / 2 + Z ω := by
  intro Q Q₀ Y hStart
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ hD₀) hMean
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀P := hQ₀Q.trans hQP
  let w := frozenHeatPrefixWeight a t h φ n
  let ψ (i : ℕ) (p : SpaceTime) :=
    if a ≤ p.1 ∧ p.1 < t i then heatFlow (φ i) (t i - p.1) p.2 else 0
  let S := Finset.range n
  have hφm (i : ℕ) (hi : i < n) := (hφC i hi).measurable
  have hφB (i : ℕ) (hi : i < n) (x : ℝ) : |φ i x| ≤ 1 :=
    (abs_of_nonneg (hφ₀ i hi x)).trans_le (hφ₁ i hi x)
  let bV := regularizedDriftSource η V.control V.field
  have hbV := predictable_regularizedDriftSource η V.control V.field V.control_predictable V.field_predictable
  have hbI := (V.integrableSource_of_support hη hSupV).1
  have hFreeze (ω : Ω) (q x : ℝ) (hq : a < q) : bV ω q x = 0 := by
    have hz := hSupV ω q x (ha.trans hq) (fun he => hq.not_ge he.1.2)
    simp [bV, regularizedDriftSource, hz]
  have hG (i : ℕ) (hi : i < n) :
      ∃ g : PredictableL2 F,
        g.val = (fun z => ψ i z.2 * regularizedCoeff η (V.field z.1 z.2.1 z.2.2)) ∧
        ∀ᵐ ω ∂P, Y i (t i) ω - Y i a ω = W.walshProcess g T ω := by
    obtain ⟨g, hg, hYe⟩ := (V.prescribedMildOn (T := T) hf hBf hInitV).exists_frozen_backward_heat
      hη ha (ht i hi).1 le_rfl (ht i hi).2.1 hf hfI hbV hbI hFreeze (hφC i hi) (hφI i hi) (hφB i hi)
    have hTe := W.walshProcess_ae_eq_integral_of_support g T fun z hz => by
      rw [hg]
      dsimp only
      rw [if_neg (fun he : a ≤ z.2.1 ∧ z.2.1 < t i =>
        hz ⟨mem_univ _, ⟨ha.trans_le he.1, he.2.le.trans (ht i hi).2.1⟩, mem_univ _⟩), zero_mul]
    refine ⟨g, hg, ?_⟩
    filter_upwards [hYe, hTe] with ω h₁ h₂
    exact h₁.trans h₂.symm
  choose g' hg' hY' using hG
  let g (i : ℕ) := if hi : i < n then g' i hi else k
  have hg (i : ℕ) (hi : i < n) :
      (g i).val = (fun z => ψ i z.2 * regularizedCoeff η (V.field z.1 z.2.1 z.2.2)) := by
    simpa only [g, dif_pos hi] using hg' i hi
  have hYg : ∀ᵐ ω ∂Q₀, ∀ i < n, Y i (t i) ω - Y i a ω = W.walshProcess (g i) T ω := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i < n
    · filter_upwards [hQ₀P.ae_le (hY' i hi)] with ω ho _
      simpa only [g, dif_pos hi] using ho
    · exact ae_of_all _ fun _ h => (hi h).elim
  let G := PredictableL2.finsetLinear S (fun i => (h i)⁻¹) g
  have hGVal : G.val = fun z => w z.2 * regularizedCoeff η (V.field z.1 z.2.1 z.2.2) := by
    funext z
    change (∑ i ∈ S, (h i)⁻¹ * (g i).val z) = _
    change _ = (∑ i ∈ S, (h i)⁻¹ * ψ i z.2) * regularizedCoeff η (V.field z.1 z.2.1 z.2.2)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by
      rw [hg i (Finset.mem_range.mp hi)]
      ring
  obtain ⟨hC, _, hwₐ, hwm, hwI, hwcell⟩ :=
    frozenHeatPrefixWeight_bounds ha.le t h φ n (fun i hi => (ht i hi).2.1)
      hh hφm hφI hφ₀ hφ₁
  obtain ⟨c, hcm, hc, hwc, hcI⟩ :=
    frozenHeatPrefixWeight_time_envelope haT t h φ n ht hh hφm hφ₀ hφ₁
  obtain ⟨A, _, hAm, _, _, hAb, hAgree, _, hIso⟩ :=
    U.frozen_stopped_weighted_isometry hη ha haT hf hfI hBf V hSupU hSupV hPosU hPosV hOrder
      k G hk w c hC hcm (fun q => (hc q).1) (fun q => (hc q).2) hwc
      (fun z hz => hwₐ z hz.2) hwm hwI hwcell hGVal hd hdL hd₀ hD hD₀ hMean hDm hDnoise
      (fun q hq => (hDgap q hq).mono fun _ h hd => h (Or.inl hd)) hτ hτB hδ hCap
  let cut : Set (Ω × SpaceTime) := {z | z.2.1 ≤ τ z.1}
  have hcut := F.predictable_throughStoppingTime hτ (fun ω => ha.le.trans (hτB ω).1)
  let X := G.restrict cut hcut
  let Z (ω : Ω) := W.walshProcess X T ω - A T ω
  have he := hIso E hE hEQ
  let v : Ω × SpaceTime → ℝ := cut.indicator
    (fun z => regularizedCoeff η (V.field z.1 z.2.1 z.2.2))
  have hXVal : X.val = fun z => w z.2 * v z := by
    funext z
    change cut.indicator G.val z = _
    rw [hGVal]
    by_cases hz : z ∈ cut <;> simp [v, hz]
  have hCoeff : Continuous (regularizedCoeff η) :=
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub
      continuous_const
  have hvm : Measurable v :=
    ((hCoeff.measurable.comp V.field_predictable).indicator hcut).mono F.predictable_le le_rfl
  have hYV (ω : Ω) (q x : ℝ) (hq : q ∈ Ioc a T) : 0 ≤ V.field ω q x :=
    hPosV ω q x ⟨ha.trans hq.1, hq.2⟩
  have hBound (ω : Ω) (q x : ℝ) (hq : q ∈ Ioc a T) : v (ω, q, x) ^ 2 ≤ V.field ω q x := by
    by_cases hz : (ω, q, x) ∈ cut
    · simpa only [v, indicator_of_mem hz] using regularizedCoeff_sq_le hη (hYV ω q x hq)
    · simpa only [v, indicator_of_notMem hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hYV ω q x hq
  have hSpatial (q : ℝ) (hq : q ∈ Ioc a T) : ∀ᵐ ω ∂Q₀, Integrable (fun x => V.field ω q x) :=
    hQ₀P.ae_le (V.integrable_spatial_field hη hf hfI hBf (ha.trans hq.1) hSupV
      (fun ω x => hYV ω q x hq)).prod_right_ae
  have hTest (i : ℕ) (hi : i < n) (q : ℝ) (hq : q ∈ Ioc a T) (hqt : q < t i) :
      Integrable (Y i q) Q₀ ∧ (∫ ω, Y i q ω ∂Q₀) ≤ h i * b i + (q - a) / 2 := by
    have hhTest := U.frozen_tilted_heat_mean_le hη ha hq.1.le hqt.le hq.2 hf hfI hBf V hInitV
      hSupU hSupV hPosU hPosV hOrder k hk hd hdL hD hD₀ hDT₂ hDa hDnoise hE hEP (fun ω _ => hd₀ ω)
      (fun r hr => (hDgap r ⟨hr.1, hr.2.trans hq.2⟩).mono fun _ h hw => h (Or.inr hw))
      (hφC i hi) (hφI i hi) (hφ₀ i hi) (hφ₁ i hi)
    exact ⟨hhTest.1, hhTest.2.trans (add_le_add_right (hStart i hi) _)⟩
  have hEn := frozenHeatPrefix_energy_bound (Q := Q₀) n t h b φ ht hh hb hRatio hφm hφ₀ hφ₁
    (fun p => V.field p.1 p.2.1 p.2.2) v (V.field_predictable.mono F.predictable_le le_rfl)
    hvm hYV hBound hSpatial hTest
  let ν := volume.restrict (Ioc a T)
  have hBr : (∫ ω, X.crossEnergy X T ω - X.crossEnergy X a ω ∂Q₀) =
      ∫ z, (w z.2 * v z) ^ 2 ∂Q₀.prod (ν.prod volume) := by
    rw [integral_prod _ hEn.1]
    apply integral_congr_ae
    filter_upwards [hQ₀P.ae_le (X.crossEnergy_sub_ae_eq_intervalIntegral X ha.le haT),
      hEn.1.prod_right_ae] with ω hc hω
    change X.crossEnergy X T ω - X.crossEnergy X a ω = _ at hc
    rw [hc, intervalIntegral.integral_of_le haT, integral_prod _ hω]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      simp only [PredictableL2.crossRate, hXVal, pow_two, w]
  have hZm : Measurable Z :=
    (((W.walshProcess_martingale X).adapted T).sub (hAm T ⟨haT, le_rfl⟩)).measurable.mono
      (F.filtration.le T) le_rfl
  refine ⟨Z, hZm, he.1, he.2.trans_le (hBr.trans_le hEn.2), ?_⟩
  filter_upwards [hQ₀Q.ae_le (hAgree T), hQ₀Q.ae_le hAb, hYg,
    hQ₀P.ae_le (W.walshProcess_finsetLinear S (fun i => (h i)⁻¹) g T)] with ω hAg hA hY hSum hSurv
  have hz : Z ω + A T ω = ∑ i ∈ S, (h i)⁻¹ * (Y i (t i) ω - Y i a ω) := by
    simp only [Z, sub_add_cancel]
    rw [show W.walshProcess X T ω = W.walshProcess G T ω from hAg hSurv, hSum]
    exact Finset.sum_congr rfl fun i hi => by rw [hY i (Finset.mem_range.mp hi)]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hz
  have ha' := (le_abs_self (A T ω)).trans (hA.trans hcI)
  linarith

end SBM
