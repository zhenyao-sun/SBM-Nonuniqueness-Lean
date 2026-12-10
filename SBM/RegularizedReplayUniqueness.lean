import SBM.RegularizedStoppedTiltReplay
import SBM.RegularizedAgreementAE

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
open SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 800000 in
/-- For two self-consistent local replays with the same initial term,
white noise and Brownian coordinate, the source stops coincide almost
surely and the fields agree at fixed sites on the entire interval. -/
theorem WhiteNoise.regularized_selectedWeight_replay_ae_eq (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (D a : ℝ)
    (d : BoundedPredictableField F) (b₀ : Field Ω) (A : Set Ω) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hb₀ : ∀ ω t y, |b₀ ω t y| ≤ R₀)
    {w : Ω → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ ω y, |w ω y| ≤ R)
    {B C C' : ℝ → Ω → ℝ} {u v : Field Ω} {G H : Ω → ℝ → ℝ}
    (hCc : ∀ ω, ContinuousOn (fun t => C t ω) (Icc s (s + m)))
    (hC'c : ∀ ω, ContinuousOn (fun t => C' t ω) (Icc s (s + m)))
    (hGi : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (hHi : ∀ ω, IntervalIntegrable (H ω) volume s (s + m))
    (hG : ∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, w ω y * regularizedCoeff η (u ω r y))
    (hH : ∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, w ω y * regularizedCoeff η (v ω r y))
    {τ τ' : Ω → ℝ}
    (hτs : ∀ ω, τ ω ∈ Icc s (s + m)) (hτ's : ∀ ω, τ' ω ∈ Icc s (s + m))
    (hτG : ∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C t ω) (G ω))
    (hτ'H : ∀ᵐ ω ∂P, τ' ω = sourceStopTime m s D (fun t => C' t ω) (H ω)) :
    let b : Field Ω := fun ω t y => b₀ ω t y +
      (if ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω then clippedTiltDrift a (C t ω) * w ω y else 0)
    let c : Field Ω := fun ω t y => b₀ ω t y +
      (if ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ' ω then clippedTiltDrift a (C' t ω) * w ω y else 0)
    IsStoppingTime F.filtration τ → IsStoppingTime F.filtration τ' →
    (∀ᵐ ω ∂P, ω ∈ A → ∀ t ∈ Icc s (τ ω), C t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C r ω)) →
    (∀ᵐ ω ∂P, ω ∈ A → ∀ t ∈ Icc s (τ' ω), C' t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C' r ω)) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) →
    ∀ {M₁ M₂ : ℝ},
    (∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M₁) →
    (∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M₂) →
    (∀ t > 0, t ≤ s + m → ∀ x, ControlledMildAt W η d b u t x) →
    (∀ t > 0, t ≤ s + m → ∀ x, ControlledMildAt W η d c v t x) →
    (∀ᵐ ω ∂P, ω ∈ A → τ ω = τ' ω) ∧
      (∀ t > 0, t ≤ s + m → ∀ x, ∀ᵐ ω ∂P, u ω t x = v ω t x) ∧
      (∀ᵐ ω ∂P, ∀ r y, b ω r y = c ω r y) := by
  intro b c hτ hτ' hCe hC'e hcm hu hv M₁ M₂ hU hV hUm hVm
  let σ (ω : Ω) := min (τ ω) (τ' ω)
  have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hσs (ω : Ω) : s ≤ σ ω := le_min (hτs ω).1 (hτ's ω).1
  have hσT (ω : Ω) : σ ω ≤ s + m := (min_le_left _ _).trans (hτs ω).2
  have hCeq : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ∈ Icc s (σ ω), C t ω = C' t ω := by
    filter_upwards [hCe, hC'e] with ω h₁ h₂ hA
    exact eqOn_additiveDrift (hσs ω) (lipschitz_clippedTiltDrift a)
      ((hCc ω).mono (Icc_subset_Icc_right (hσT ω)))
      ((hC'c ω).mono (Icc_subset_Icc_right (hσT ω)))
      (fun r hr => h₁ hA r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
      (fun r hr => h₂ hA r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩)
  have hbc : ∀ᵐ ω ∂P, ∀ t y, t ≤ σ ω → b ω t y = c ω t y := by
    filter_upwards [hCeq] with ω hCeqω t y ht
    have h₁ : t ≤ τ ω := ht.trans (min_le_left _ _)
    have h₂ : t ≤ τ' ω := ht.trans (min_le_right _ _)
    by_cases hr : ω ∈ A ∧ t ∈ Ioc s (s + m)
    · have hb₁ : ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω := ⟨hr.1, hr.2, h₁⟩
      have hb₂ : ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ' ω := ⟨hr.1, hr.2, h₂⟩
      simp only [b, c, if_pos hb₁, if_pos hb₂, hCeqω hr.1 t ⟨hr.2.1.le, ht⟩]
    · have hb₁ : ¬(ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ ω) := fun h => hr ⟨h.1, h.2.1⟩
      have hb₂ : ¬(ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ' ω) := fun h => hr ⟨h.1, h.2.1⟩
      simp only [b, c, if_neg hb₁, if_neg hb₂]
  have hlim' : 0 ≤ (2 * |a|) * R := by positivity
  have hlim : 0 ≤ R₀ + (2 * |a|) * R := add_nonneg hR₀ hlim'
  have hca (ω : Ω) (t y : ℝ) : |c ω t y| ≤ R₀ + (2 * |a|) * R := by
    refine (abs_add_le _ _).trans (add_le_add (hb₀ ω t y) ?_)
    by_cases h : ω ∈ A ∧ t ∈ Ioc s (s + m) ∧ t ≤ τ' ω
    · rw [if_pos h, abs_mul]
      exact mul_le_mul (abs_clippedTiltDrift_le a _) (hbound ω y) (abs_nonneg _) (by positivity)
    · simpa only [if_neg h, abs_zero] using hlim'
  have hσ := hτ.min hτ'
  have hfields := W.regularized_ae_agrees_throughStoppingTime_of_ae hσ (fun ω => hs.trans (hσs ω))
    hη d b c u v (hbc.mono fun ω he r y _ => he r y) hcm hlim hca hu hv
    (hs.trans hsT) hU hV hUm hVm
  have hprim := F.occupationPrimitive_ae_eq_throughStoppingTime_randomWeight hσ
    (fun ω => hs.trans (hσs ω)) hs hσT hu hv hfields η w hG hH
  have hstops : ∀ᵐ ω ∂P, ω ∈ A → τ ω = τ' ω := by
    filter_upwards [hprim, hCeq, hτG, hτ'H] with ω hP hCeqω hGω hHω ha
    rcases le_total (τ ω) (τ' ω) with h | h
    · have heq (t : ℝ) (ht : t ∈ Icc s (τ ω)) :
          C t ω = C' t ω ∧ (∫ r in s..t, G ω r) = ∫ r in s..t, H ω r := by
        have ht' : t ∈ Icc s (σ ω) := by simpa only [σ, min_eq_left h] using ht
        exact ⟨hCeqω ha t ht', hP t ht'⟩
      exact hGω.trans ((sourceStopTime_congr_through hm (hCc ω) (hGi ω)
        (fun t ht => heq t (by rwa [hGω]))).symm.trans hHω.symm)
    · have heq (t : ℝ) (ht : t ∈ Icc s (τ' ω)) :
          C' t ω = C t ω ∧ (∫ r in s..t, H ω r) = ∫ r in s..t, G ω r := by
        have ht' : t ∈ Icc s (σ ω) := by simpa only [σ, min_eq_right h] using ht
        exact ⟨(hCeqω ha t ht').symm, (hP t ht').symm⟩
      exact hGω.trans ((sourceStopTime_congr_through hm (hC'c ω) (hHi ω)
        (fun t ht => heq t (by rwa [hHω]))).trans hHω.symm)
  have hcontrol : ∀ᵐ ω ∂P, ∀ r y, b ω r y = c ω r y := by
    filter_upwards [hstops, hbc] with ω hω hb r y
    by_cases ha : ω ∈ A
    · have he := hω ha
      by_cases hr : r ≤ τ ω
      · exact hb r y (le_min hr (he ▸ hr))
      · have h : ¬(ω ∈ A ∧ r ∈ Ioc s (s + m) ∧ r ≤ τ ω) := fun h => hr h.2.2
        simp only [b, c, ← he, if_neg h]
    · have h₁ : ¬(ω ∈ A ∧ r ∈ Ioc s (s + m) ∧ r ≤ τ ω) := fun h => ha h.1
      have h₂ : ¬(ω ∈ A ∧ r ∈ Ioc s (s + m) ∧ r ≤ τ' ω) := fun h => ha h.1
      simp only [b, c, if_neg h₁, if_neg h₂]
  have hum (r : ℝ) (hr : 0 < r) (hrT : r ≤ s + m) (y : ℝ) :=
    (hUm r hr hrT y).congr_control_sample_ae (hcontrol.mono fun ω he t x _ => he t x)
  refine ⟨hstops, (fun t ht htT x => ?_), hcontrol⟩
  have heq := W.regularized_ae_agrees_throughStoppingTime
    (isStoppingTime_const F.filtration (s + m)) (fun _ => hs.trans hsT)
    hη d c c u v (fun _ _ _ _ => rfl) hcm hlim hca hu hv (hs.trans hsT) hU hV hum hVm
  exact (heq t ht htT x).mono fun _ he => he htT


set_option maxHeartbeats 800000 in
/-- For two self-consistent local replays with the same initial term,
white noise and Brownian coordinate, the source stops coincide almost
surely and the fields agree at fixed sites on the entire interval. -/
theorem WhiteNoise.regularized_randomWeight_replay_ae_eq (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (D a : ℝ)
    (d : BoundedPredictableField F) (b₀ : Field Ω) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hb₀ : ∀ ω t y, |b₀ ω t y| ≤ R₀)
    {w : Ω → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ ω y, |w ω y| ≤ R)
    {B C C' : ℝ → Ω → ℝ} {u v : Field Ω} {G H : Ω → ℝ → ℝ}
    (hCc : ∀ ω, ContinuousOn (fun t => C t ω) (Icc s (s + m)))
    (hC'c : ∀ ω, ContinuousOn (fun t => C' t ω) (Icc s (s + m)))
    (hGi : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (hHi : ∀ ω, IntervalIntegrable (H ω) volume s (s + m))
    (hG : ∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, w ω y * regularizedCoeff η (u ω r y))
    (hH : ∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, w ω y * regularizedCoeff η (v ω r y))
    {τ τ' : Ω → ℝ}
    (hτs : ∀ ω, τ ω ∈ Icc s (s + m)) (hτ's : ∀ ω, τ' ω ∈ Icc s (s + m))
    (hτG : ∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C t ω) (G ω))
    (hτ'H : ∀ᵐ ω ∂P, τ' ω = sourceStopTime m s D (fun t => C' t ω) (H ω)) :
    let b : Field Ω := fun ω t y => b₀ ω t y +
      (if t ∈ Ioc s (s + m) ∧ t ≤ τ ω then clippedTiltDrift a (C t ω) * w ω y else 0)
    let c : Field Ω := fun ω t y => b₀ ω t y +
      (if t ∈ Ioc s (s + m) ∧ t ≤ τ' ω then clippedTiltDrift a (C' t ω) * w ω y else 0)
    IsStoppingTime F.filtration τ → IsStoppingTime F.filtration τ' →
    (∀ᵐ ω ∂P, ∀ t ∈ Icc s (τ ω), C t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C r ω)) →
    (∀ᵐ ω ∂P, ∀ t ∈ Icc s (τ' ω), C' t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C' r ω)) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) →
    ∀ {M₁ M₂ : ℝ},
    (∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M₁) →
    (∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M₂) →
    (∀ t > 0, t ≤ s + m → ∀ x, ControlledMildAt W η d b u t x) →
    (∀ t > 0, t ≤ s + m → ∀ x, ControlledMildAt W η d c v t x) →
    (τ =ᵐ[P] τ') ∧
      (∀ t > 0, t ≤ s + m → ∀ x, ∀ᵐ ω ∂P, u ω t x = v ω t x) := by
  intro b c hτ hτ' hCe hC'e hcm hu hv M₁ M₂ hU hV hUm hVm
  have h := W.regularized_selectedWeight_replay_ae_eq hη hs hm D a d b₀ univ hR₀ hb₀ hR hbound
    (B := B) hCc hC'c hGi hHi hG hH hτs hτ's hτG hτ'H
  have he := h hτ hτ'
    (hCe.mono fun _ he _ => he) (hC'e.mono fun _ he _ => he)
    (by simpa only [mem_univ, true_and] using hcm) hu hv hU hV
    (by simpa only [mem_univ, true_and] using hUm) (by simpa only [mem_univ, true_and] using hVm)
  exact ⟨he.1.mono fun _ hw => hw (mem_univ _), he.2.1⟩


set_option maxHeartbeats 800000 in
/-- For two self-consistent local replays with the same initial term,
white noise and Brownian coordinate, the source stops coincide almost
surely and the fields agree at fixed sites on the entire interval. -/
theorem WhiteNoise.regularized_replay_ae_eq (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (D a : ℝ)
    (d : BoundedPredictableField F) {w : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ y, |w y| ≤ R)
    {B C C' : ℝ → Ω → ℝ} {u v : Field Ω} {G H : Ω → ℝ → ℝ}
    (hCc : ∀ ω, ContinuousOn (fun t => C t ω) (Icc s (s + m)))
    (hC'c : ∀ ω, ContinuousOn (fun t => C' t ω) (Icc s (s + m)))
    (hGi : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (hHi : ∀ ω, IntervalIntegrable (H ω) volume s (s + m))
    (hG : ∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, w y * regularizedCoeff η (u ω r y))
    (hH : ∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, w y * regularizedCoeff η (v ω r y))
    {τ τ' : Ω → ℝ}
    (hτs : ∀ ω, τ ω ∈ Icc s (s + m)) (hτ's : ∀ ω, τ' ω ∈ Icc s (s + m))
    (hτG : ∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C t ω) (G ω))
    (hτ'H : ∀ᵐ ω ∂P, τ' ω = sourceStopTime m s D (fun t => C' t ω) (H ω)) :
    let b := stopControl τ (clippedTiltControl s (s + m) a C w)
    let c := stopControl τ' (clippedTiltControl s (s + m) a C' w)
    IsStoppingTime F.filtration τ → IsStoppingTime F.filtration τ' →
    (∀ᵐ ω ∂P, ∀ t ∈ Icc s (τ ω), C t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C r ω)) →
    (∀ᵐ ω ∂P, ∀ t ∈ Icc s (τ' ω), C' t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C' r ω)) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) →
    Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) →
    ∀ {M₁ M₂ : ℝ},
    (∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M₁) →
    (∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M₂) →
    (∀ t > 0, t ≤ s + m → ∀ x, ControlledMildAt W η d b u t x) →
    (∀ t > 0, t ≤ s + m → ∀ x, ControlledMildAt W η d c v t x) →
    (τ =ᵐ[P] τ') ∧
      (∀ t > 0, t ≤ s + m → ∀ x, ∀ᵐ ω ∂P, u ω t x = v ω t x) := by
  intro b c hτ hτ' hCe hC'e hcm hu hv M₁ M₂ hU hV hUm hVm
  have he (X : ℝ → Ω → ℝ) (τ₀ : Ω → ℝ) (ω : Ω) (t y : ℝ) :
      (0 : ℝ) + (if t ∈ Ioc s (s + m) ∧ t ≤ τ₀ ω then clippedTiltDrift a (X t ω) * w y else 0) =
      stopControl τ₀ (clippedTiltControl s (s + m) a X w) ω t y := by
    by_cases h₁ : t ∈ Ioc s (s + m) <;> by_cases h₂ : t ≤ τ₀ ω <;>
      simp [h₁, h₂, stopControl, clippedTiltControl]
  have h := W.regularized_randomWeight_replay_ae_eq hη hs hm D a d (fun _ _ _ => 0)
    (R₀ := 0) le_rfl (fun _ _ _ => by simp) hR (fun _ y => hbound y)
    (B := B) hCc hC'c hGi hHi hG hH hτs hτ's hτG hτ'H
  dsimp only at h
  simp only [he] at h
  exact h hτ hτ' hCe hC'e hcm hu hv hU hV hUm hVm

end SBM
