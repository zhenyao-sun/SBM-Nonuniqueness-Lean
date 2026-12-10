import SBM.RegularizedResponseStoppedHeat
import SBM.SelectionAnnularCutoff
import SBM.StoppedAnnularProductLaw
import SBM.StoppedAnnularSource
import SBM.AnnularResponseQuantitative

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

open SelectionScreenedVariance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 4600000 in
/-- The actual four-field backward test gives the moving-annulus estimate
from its spatial slices, selected gap tails and pathwise source budgets. -/
theorem PrescribedRegularizedMildOn.annular_response_of_selected_slices
    {η a H T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H) (hHT : H ≤ T)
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
    {m θ β κ c₀ α L₀ B₀ Ls center : ℝ} (hm : 0 < m) (hh : m + (H - a) ≤ 1)
    (hκ : κ < 1) (hc₀ : 0 < c₀) (hα : 0 < α) (hL₀ : 0 ≤ L₀)
    (hB₀ : 0 ≤ B₀) (hLs : 0 ≤ Ls)
    (Z : Field Ω) (Vstop : ℝ → Ω → ℝ) :
    let h := m + (H - a)
    let radius := h ^ θ
    let D (ω : Ω) (r x : ℝ) := (u ω r x - v ω r x) + (w ω r x - y ω r x)
    let S (ω : Ω) (r x : ℝ) := (b ω r x - c ω r x) + (d ω r x - e ω r x)
    let σ (ω : Ω) (r x : ℝ) :=
      (regularizedCoeff η (u ω r x) - regularizedCoeff η (v ω r x)) +
      (regularizedCoeff η (w ω r x) - regularizedCoeff η (y ω r x))
    let Q₀ := (likelihoodMeasure P (A T))[|E]
    let Hstop (v : ℝ) (ω : Ω) := Vstop (min v (τ ω)) ω
    (∀ r ∈ Icc a H, ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 0 ≤ D ω r x) →
    (∀ᵐ ω ∂Q₀, ∀ᵐ x ∂volume, D ω a x = 0) →
    (∀ᵐ ω ∂Q₀, (∫ p in Ioc a H ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ Ls) →
    (∀ᵐ ω ∂Q₀, (∫ p in Ioc a H ×ˢ {x : ℝ | |x - center| ≤ 4 * radius}, |S ω p.1 p.2| ∂intensity) ≤
      Ls * h ^ (θ * β)) →
    (∀ r ∈ Icc a H, ∀ᵐ ω ∂Q₀, Integrable (D ω r)) →
    (∀ r ∈ Ioc a H, Integrable (Hstop r) Q₀ ∧ 0 ≤ᵐ[Q₀] Hstop r) →
    (∀ r ∈ Ioc a H, (∫ ω, Hstop r ω ∂Q₀) ≤ L₀) →
    (∀ r ∈ Ioc a H, ∀ᵐ ω ∂Q₀, r ≤ τ ω →
      (∫ x, D ω r x) = Hstop r ω ∧ c₀ * (m + (r - a)) ^ (1 + κ) ≤ M r ω ∧
      ∀ᵐ x ∂volume, σ ω r x ^ 2 ≤ 2 * D ω r x ∧ j ω r x ^ 2 ≤ Z ω r x) →
    (∀ r ∈ Ioc a H, ∀ᵐ ω ∂Q₀, Integrable (Z ω r) ∧ (∫ x, Z ω r x) = M r ω ∧
      0 < M r ω ∧ ∀ᵐ x ∂volume, 0 ≤ Z ω r x) →
    (∀ r ∈ Ioc a H,
      (∫ ω, ∫ x in {x | radius / 2 < |x - center|}, Z ω r x / M r ω ∂volume ∂Q₀) ≤
        B₀ * Real.exp (-α * radius ^ 2 / h)) →
    (∀ r ∈ Ioc a H, Measurable (fun z : Ω × ℝ => Z z.1 r z.2) ∧ Measurable (M r)) →
    ∀ n : ℕ, θ * β ≤ (1 - 2 * θ) * n →
      let cstar := min (α / 2) (1 / 64)
      let C₁ := (1 + Real.sqrt 2) * Ls
      let C₂ := Real.sqrt (2 / c₀) * (Real.sqrt L₀ * (Real.sqrt B₀ + Real.sqrt 2))
      (∫ ω in {ω | H < τ ω}, (∫ x : ℝ in {x | radius ≤ |x - center| ∧ |x - center| ≤ 2 * radius}, D ω H x) ∂Q₀) ≤
        (C₁ + (C₁ + C₂ / ((1 - κ) / 2)) * ((n.factorial : ℝ) / cstar ^ n)) * h ^ (θ * β) := by
  intro h radius D S σ Q₀ Hstop hPos hZero hBudget hLocal hSpatial hStop hMean hSlice
    hGap hTail hMeas n hn cstar C₁ C₂
  let Q := likelihoodMeasure P (A T)
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hA.integrable T) (ae_of_all _ hA₀) hAT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQ₀P := hQ₀Q.trans hQP
  have hpos : 0 < h := add_pos_of_pos_of_nonneg hm (sub_nonneg.mpr haH)
  have hr : 0 < radius := Real.rpow_pos_of_pos hpos _
  have hC : 0 < cstar := lt_min (by positivity) (by norm_num)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  obtain ⟨φ₀, hφ₀, _, hφ₀I, hφ₀B, hφ₀One, hφ₀Sup⟩ := SelectionAnnularHeat.exists_annular_cutoff hr
  let φ (x : ℝ) := φ₀ (x - center)
  have hφ : Continuous φ := hφ₀.continuous.comp (continuous_id.sub continuous_const)
  have hφI : Integrable φ := hφ₀I.comp_sub_right center
  have hφB (x : ℝ) : 0 ≤ φ x ∧ φ x ≤ 1 := hφ₀B (x - center)
  have hφOne (x : ℝ) (hx : radius ≤ |x - center|) (hy : |x - center| ≤ 2 * radius) : φ x = 1 :=
    hφ₀One (x - center) hx hy
  have hφSup (x : ℝ) (hx : φ x ≠ 0) : 3 * radius / 4 ≤ |x - center| ∧ |x - center| ≤ 3 * radius :=
    hφ₀Sup (x - center) hx
  let ψ (r x : ℝ) := heatFlow φ (H - r) x
  have hφAbs (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφB x).1).trans_le (hφB x).2
  obtain ⟨hFI, _, hJi, hBack⟩ := U.response_stopped_backward_heat_le hη ha haH hHT hf hfI
    V X Y hb hc hd he hbi hci hdi hei hφ hφI hφAbs k j hk hd₀ hdL hA hA₀ hAT
    hAm hAN hτ hτI hδ hCap hE hEQ M hMass (fun x => (hφB x).1) hPos hZero hBudget
  let Source (ω : Ω) := ∫ r in a..H, if r ≤ τ ω then ∫ x, ψ r x * S ω r x else 0
  let Rate (z : Ω × ℝ) := if z.2 ≤ τ z.1 then
    (∫ x, ψ z.2 x * σ z.1 z.2 x * j z.1 z.2 x) / M z.2 z.1 else 0
  let Drift (r : ℝ) := ∫ ω, Rate (ω, r) ∂Q₀
  let R (ω : Ω) := ∫ x in {x | radius ≤ |x - center| ∧ |x - center| ≤ 2 * radius}, D ω H x
  let Surv := {ω | H < τ ω}
  have hSurv : MeasurableSet Surv := hτ.measurableSpace_le _ (hτ.measurableSet_gt' H)
  have hRmean : (∫ ω in Surv, R ω ∂Q₀) ≤
      ∫ ω in Surv, (∫ x, ψ H x * D ω H x) ∂Q₀ := by
    rw [← integral_indicator hSurv, ← integral_indicator hSurv]
    have hJ' : Integrable (Surv.indicator (fun ω => ∫ x, ψ H x * D ω H x)) Q₀ := hJi
    refine integral_mono_of_nonneg ?_ hJ' ?_
    · filter_upwards [hQ₀P.ae_le (hPos H ⟨haH, le_rfl⟩)] with ω hw
      by_cases hω : ω ∈ Surv
      · rw [indicator_of_mem hω]
        exact integral_nonneg_of_ae (ae_restrict_of_ae hw)
      · rw [indicator_of_notMem hω]
        exact le_rfl
    · filter_upwards [hQ₀P.ae_le (hPos H ⟨haH, le_rfl⟩), hSpatial H ⟨haH, le_rfl⟩] with ω hw hI
      by_cases hω : ω ∈ Surv
      · rw [indicator_of_mem hω, indicator_of_mem hω]
        have hSet : MeasurableSet {x : ℝ | radius ≤ |x - center| ∧ |x - center| ≤ 2 * radius} :=
          (measurableSet_le measurable_const
            (continuous_abs.measurable.comp (measurable_id.sub measurable_const))).inter
            (measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const)
        rw [show R ω = ∫ x in {x | radius ≤ |x - center| ∧ |x - center| ≤ 2 * radius}, D ω H x from rfl,
          ← integral_indicator hSet]
        have hψH : ψ H = φ := funext fun x => by simp [ψ, heatFlow]
        rw [hψH]
        apply integral_mono_ae (hI.indicator hSet)
          (hI.bdd_mul (hφ.measurable.aestronglyMeasurable)
            ⟨1, fun x => by rw [Real.norm_eq_abs]; exact hφAbs x⟩)
        filter_upwards [hw] with x hx
        change {x : ℝ | radius ≤ |x - center| ∧ |x - center| ≤ 2 * radius}.indicator (D ω H) x ≤ φ x * D ω H x
        by_cases hX : x ∈ {x : ℝ | radius ≤ |x - center| ∧ |x - center| ≤ 2 * radius}
        · rw [indicator_of_mem hX, hφOne x hX.1 hX.2, one_mul]
        · rw [indicator_of_notMem hX]
          exact mul_nonneg (hφB x).1 hx
      · simp only [indicator_of_notMem hω, le_refl]
  have hBack' : (∫ ω in Surv, R ω ∂Q₀) ≤ (∫ ω, Source ω ∂Q₀) + ∫ r in Ioc a H, Drift r := by
    refine hRmean.trans (hBack.trans_eq ?_)
    change (∫ ω, Source ω ∂Q₀) + (∫ ω, (∫ r in a..H, Rate (ω,r)) ∂Q₀) = _
    congr 1
    simp only [intervalIntegral.integral_of_le haH]
    exact (integral_prod _ hFI).symm.trans (integral_prod_symm _ hFI)
  have hSource : (∫ ω, Source ω ∂Q₀) ≤ C₁ * h ^ (θ * β) +
      C₁ * Real.exp (-cstar * h ^ (2 * θ - 1)) := by
    have hSm : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) :=
      (((hb.sub hc).add (hd.sub he)).mono F.predictable_le le_rfl)
    have hSI : Integrable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) (P.prod intensity) :=
      (hbi.sub hci).add (hdi.sub hei)
    have hS := expected_stopped_annular_source_le hQ₀P ha.le haH hr
      (le_add_of_nonneg_left hm.le)
      (hτ.measurable.mono hτ.measurableSpace_le le_rfl) hSm hSI hBudget hLocal
      hφ.measurable (fun x => (hφB x).1) (fun x => (hφB x).2) hφSup
    refine hS.trans (add_le_add ?_ ?_)
    · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos.le _)
      dsimp [C₁]
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    · have hpow : radius ^ 2 / h = h ^ (2 * θ - 1) := by
        dsimp only [radius]
        rw [← Real.rpow_mul_natCast hpos.le, Real.rpow_sub hpos, Real.rpow_one]
        congr 2
        ring
      have he : Real.exp (-(radius ^ 2) / (64 * h)) ≤ Real.exp (-cstar * h ^ (2 * θ - 1)) := by
        rw [show -(radius ^ 2) / (64 * h) = -(1 / 64) * (radius ^ 2 / h) by ring, hpow]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
          (Real.rpow_nonneg hpos.le _))
      rw [mul_right_comm]
      exact mul_le_mul (show Real.sqrt 2 * Ls ≤ C₁ by dsimp [C₁]; linarith)
        he (Real.exp_nonneg _) hC₁
  have hDri : IntegrableOn Drift (Ioc a H) := hFI.swap.integral_prod_left
  have hDrift (r : ℝ) (hrH : r ∈ Ioc a H) :
      Drift r ≤ C₂ * Real.exp (-cstar * h ^ (2 * θ - 1)) * (m + (r - a)) ^ (-(1 + κ) / 2) := by
    have hrT : r ∈ Ioc a T := ⟨hrH.1, hrH.2.trans hHT⟩
    let Wt := {ω : Ω | r ≤ τ ω}
    have hWt : MeasurableSet Wt := hτ.measurableSpace_le _ (hτ.measurableSet_ge' r)
    have hDm : Measurable (fun z : Ω × ℝ => D z.1 r z.2) :=
      (((U.predictable.sub V.predictable).add (X.predictable.sub Y.predictable)).mono
        F.predictable_le le_rfl).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hCoeff : Continuous (regularizedCoeff η) :=
      (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub
        continuous_const
    have hCoe {z : Field Ω}
        (hp : Measurable[F.predictable] (fun p : Ω × SpaceTime => z p.1 p.2.1 p.2.2)) :
        Measurable (fun p : Ω × ℝ => regularizedCoeff η (z p.1 r p.2)) :=
      hCoeff.measurable.comp ((hp.mono F.predictable_le le_rfl).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    have hσm : Measurable (fun z : Ω × ℝ => σ z.1 r z.2) :=
      ((hCoe U.predictable).sub (hCoe V.predictable)).add ((hCoe X.predictable).sub (hCoe Y.predictable))
    have hjm : Measurable (fun z : Ω × ℝ => j z.1 r z.2) := by
      have he : (fun z : Ω × ℝ => j z.1 r z.2) = fun z => k.val (z.1, r, z.2) := by
        funext z
        rw [hk, indicator_of_mem, indicator_of_mem]
        · exact ⟨mem_univ _, ⟨ha.trans hrT.1, hrT.2⟩, mem_univ _⟩
        · exact fun h => hrT.1.not_ge h.2.1.2
      rw [he]
      exact (k.predictable.mono F.predictable_le le_rfl).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hNear : ∀ᵐ ω ∂Q₀, ω ∈ Wt →
        Integrable (D ω r) ∧ (∫ x, D ω r x) = Hstop r ω ∧
        c₀ * (m + (r - a)) ^ (1 + κ) ≤ M r ω ∧
        ∀ᵐ x ∂volume, 0 ≤ D ω r x ∧ σ ω r x ^ 2 ≤ 2 * D ω r x ∧ j ω r x ^ 2 ≤ Z ω r x := by
      filter_upwards [hSpatial r ⟨hrH.1.le, hrH.2⟩, hSlice r hrH,
        hQ₀P.ae_le (hPos r ⟨hrH.1.le, hrH.2⟩)] with ω hi he hp hw
      obtain ⟨hmass, hfloor, hsig⟩ := he hw
      exact ⟨hi, hmass, hfloor, hp.and hsig⟩
    have hψm : Measurable (fun z : Ω × ℝ => ψ r z.2) :=
      ((measurable_heatFlow_pair hφ.measurable).comp
        (measurable_const.prodMk measurable_id)).comp measurable_snd
    have hClock : 0 < m + (r - a) := add_pos hm (sub_pos.mpr hrH.1)
    have hCent (x : ℝ) : heatFlow φ (H - r) x = heatFlow φ₀ (H - r) (x - center) := by
      have heq : (fun z => φ (center + z)) = φ₀ := by
        funext z
        simp only [φ, add_sub_cancel_left]
      simpa only [heq, add_sub_cancel] using (heatFlow_translate φ center (H - r) (x - center)).symm
    have hRateBound := stopped_annular_cross_le hWt hDm (hMeas r hrH).1 hjm hσm
      (hMeas r hrH).2 (show 0 < c₀ * (m + (r - a)) ^ (1 + κ) by positivity)
      (hStop r hrH).1 (hStop r hrH).2 (hMean r hrH) hNear (hGap r hrH)
      (y := fun z : Ω × ℝ => z.2 - center) (measurable_snd.sub measurable_const) hψm
      (fun z => heatFlow_nonneg_of_nonneg (fun x => (hφB x).1) _ _)
      (fun z => (le_abs_self _).trans (abs_heatFlow_le hφ.measurable hφAbs _ _))
      (show 0 ≤ Real.sqrt 2 * Real.exp (-(radius ^ 2) / (64 * h)) by positivity) (hTail r hrH)
      (fun z hz => by
        change heatFlow φ (H - r) z.2 ≤ _
        rw [hCent]
        exact SelectionAnnularHeat.annular_heat_le (fun x => (hφ₀B x).1)
          (fun x => (hφ₀B x).2) hr (show H - r ≤ h by dsimp [h]; linarith [hrH.1])
          hφ₀Sup (Or.inl hz))
    have he : (∫ ω, Rate (ω,r) ∂Q₀) = ∫ ω in Wt,
        (∫ x, ψ r x * (j ω r x * σ ω r x)) / M r ω ∂Q₀ := by
      rw [← integral_indicator hWt]
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        by_cases hω : ω ∈ Wt
        · change (if r ≤ τ ω then (∫ x, ψ r x * σ ω r x * j ω r x) / M r ω else 0) = _
          rw [if_pos (show r ≤ τ ω from hω), indicator_of_mem hω]
          congr 1
          apply integral_congr_ae
          exact ae_of_all _ fun _ => by ring
        · rw [indicator_of_notMem hω]
          exact if_neg hω
    change (∫ ω, Rate (ω,r) ∂Q₀) ≤ _
    rw [he, ← integral_indicator hWt]
    refine hRateBound.2.trans ?_
    rw [response_floor_weight hc₀ hClock]
    have hh' := annular_gaussian_errors_le (θ := θ) hα hpos hB₀
    calc
      _ ≤ (Real.sqrt (2 / c₀) * (m + (r - a)) ^ (-(1 + κ) / 2)) *
          Real.sqrt L₀ * ((Real.sqrt B₀ + Real.sqrt 2) * Real.exp (-cstar * h ^ (2 * θ - 1))) :=
        mul_le_mul_of_nonneg_left hh' (by positivity)
      _ = _ := by dsimp [C₂]; ring
  exact annular_response_power_le hm haH hh hκ hC hC₁ hC₂ hDri hDrift hSource hBack' n hn

end SBM
