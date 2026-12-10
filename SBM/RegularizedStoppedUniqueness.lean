import SBM.RegularizedStoppedDifference

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Two regularized fields with the same free term and common bounded
multiplier on the active stochastic interval agree at each
deterministic site. The inputs here vanish after the stop. -/
theorem WhiteNoise.stoppedControlled_ae_eq
    (W : WhiteNoise F) {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F)
    (b : Field Ω) (hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hba : ∀ ω t x, |b ω t x| ≤ B)
    (u v : BoundedPredictableField F) (τ : Ω → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ p : SpaceTime, p.1 ≤ 0 →
      (fun ω => u.val ω p.1 p.2) =ᵐ[P] fun ω => v.val ω p.1 p.2)
    (hafter : ∀ ω t x, τ ω < t → u.val ω t x = v.val ω t x)
    (hu : ∀ t > 0, t ≤ T → ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u.val t x ∧
      ∀ᵐ ω ∂P, t ≤ τ ω → u.val ω t x = d.val ω t x + W.walshIntegral.integral g ω +
        driftConvolution (regularizedDriftSource η b u.val) ω t x)
    (hv : ∀ t > 0, t ≤ T → ∀ x, ∃ h : PredictableL2 F,
      h.val = regularizedConvolutionIntegrand η v.val t x ∧
      ∀ᵐ ω ∂P, t ≤ τ ω → v.val ω t x = d.val ω t x + W.walshIntegral.integral h ω +
        driftConvolution (regularizedDriftSource η b v.val) ω t x) :
    ∀ p : SpaceTime, p.1 ≤ T → (fun ω => u.val ω p.1 p.2) =ᵐ[P] fun ω => v.val ω p.1 p.2 := by
  classical
  let E (p : SpaceTime) := ∫ ω, (u.val ω p.1 p.2 - v.val ω p.1 p.2) ^ 2 ∂P
  have hpos (p : SpaceTime) : 0 ≤ E p := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨A₁, _, hun⟩ := u.exists_integral_sq_bound
  obtain ⟨A₂, _, hvn⟩ := v.exists_integral_sq_bound
  have hE (p : SpaceTime) : E p ≤ 2 * A₁ + 2 * A₂ := by
    have hi₁ := (u.squareIntegrable p).integrable_sq
    have hi₂ := (v.squareIntegrable p).integrable_sq
    calc
      _ ≤ ∫ ω, 2 * (u.val ω p.1 p.2) ^ 2 + 2 * (v.val ω p.1 p.2) ^ 2 ∂P :=
        integral_mono (((u.squareIntegrable p).sub (v.squareIntegrable p)).integrable_sq)
          ((hi₁.const_mul 2).add (hi₂.const_mul 2)) (fun ω => by
            simp only [Pi.sub_apply]
            nlinarith [sq_nonneg (u.val ω p.1 p.2 + v.val ω p.1 p.2)])
      _ = 2 * (∫ ω, (u.val ω p.1 p.2) ^ 2 ∂P) + 2 * (∫ ω, (v.val ω p.1 p.2) ^ 2 ∂P) := by
        rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hun p) (by norm_num))
        (mul_le_mul_of_nonneg_left (hvn p) (by norm_num))
  have hae (p : SpaceTime) (hp : E p = 0) :
      (fun ω => u.val ω p.1 p.2) =ᵐ[P] fun ω => v.val ω p.1 p.2 := by
    have h := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (((u.squareIntegrable p).sub (v.squareIntegrable p)).integrable_sq)).mp hp
    filter_upwards [h] with ω hω
    exact sub_eq_zero.mp (pow_eq_zero hω)
  have hEzero (p : SpaceTime) (hp : ((fun ω => u.val ω p.1 p.2) =ᵐ[P] fun ω => v.val ω p.1 p.2)) :
      E p = 0 := by
    apply Eq.trans (integral_congr_ae ?_) (integral_zero Ω ℝ)
    filter_upwards [hp] with ω hω
    change u.val ω p.1 p.2 = v.val ω p.1 p.2 at hω
    simp [hω]
  obtain ⟨Δ, hΔ, hnoise, hdrift⟩ := exists_regularized_controlled_time hη hB
  let K := (2 * Real.sqrt η)⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have hstep (a : ℝ) (ha : 0 ≤ a)
      (hprev : ∀ p : SpaceTime, p.1 ≤ a → p.1 ≤ T → E p = 0) :
      ∀ p : SpaceTime, p.1 ≤ a + Δ → p.1 ≤ T → E p = 0 := by
    let S : Set ℝ := E '' {p : SpaceTime | p.1 ≤ a + Δ ∧ p.1 ≤ T}
    have hS : S.Nonempty := ⟨E (0, 0), (0, 0), ⟨ha.trans (le_add_of_nonneg_right hΔ.le), hT⟩, rfl⟩
    have hSbd : BddAbove S := by
      refine ⟨2 * A₁ + 2 * A₂, fun x hx => ?_⟩
      obtain ⟨p, _, heq⟩ := hx
      rw [← heq]
      exact hE p
    let M := sSup S
    have hM (p : SpaceTime) (hp : p.1 ≤ a + Δ) (ht : p.1 ≤ T) : E p ≤ M :=
      le_csSup hSbd ⟨p, ⟨hp, ht⟩, rfl⟩
    have hMn : 0 ≤ M := (hpos (0, 0)).trans (hM (0, 0) (ha.trans (le_add_of_nonneg_right hΔ.le)) hT)
    have hshrink (p : SpaceTime) (hp : p.1 ≤ a + Δ) (hpT : p.1 ≤ T) : E p ≤ M / 4 := by
      by_cases hpa : p.1 ≤ a
      · rw [hprev p hpa hpT]
        positivity
      have hap : a < p.1 := lt_of_not_ge hpa
      have ht : 0 < p.1 := ha.trans_lt hap
      obtain ⟨g, hg, hgt⟩ := hu p.1 ht hpT p.2
      obtain ⟨h, hh, hht⟩ := hv p.1 ht hpT p.2
      have hlen : p.1 - a ≤ Δ := by linarith
      have hbound₁ := hnoise (p.1 - a) hlen
      have hd := hdrift (p.1 - a) hlen
      have hbound₂ : (p.1 - a) ^ 2 * (B * K) ^ 2 ≤ 1 / 16 := by
        rw [← mul_pow]
        have hpow := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hap.le) (mul_nonneg hB hK)) hd 2
        norm_num at hpow ⊢
        exact hpow
      calc
        _ ≤ 2 * ((K ^ 2 * (Real.sqrt (p.1 - a) / Real.sqrt Real.pi)) +
            (p.1 - a) ^ 2 * (B * K) ^ 2) * M :=
          W.integral_sq_sub_stoppedControlled_le hη d b hbm hB hba u v τ ha hap p.2
            (fun q hq => hae q (hprev q hq (hq.trans (hap.le.trans hpT)))) (fun ω => hafter ω p.1 p.2)
            g h hg hh hgt hht (fun q hq => hM q (hq.trans hp) (hq.trans hpT))
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right (add_le_add hbound₁ hbound₂) hMn
          linarith
    have hineq : M ≤ M / 4 := by
      apply csSup_le hS
      intro y hy
      obtain ⟨p, hp, heq⟩ := hy
      rw [← heq]
      exact hshrink p hp.1 hp.2
    have hMz : M = 0 := by linarith
    exact fun p hp hpT => le_antisymm ((hM p hp hpT).trans_eq hMz) (hpos p)
  have hind (n : ℕ) : ∀ p : SpaceTime, p.1 ≤ (n : ℝ) * Δ → p.1 ≤ T → E p = 0 := by
    induction n with
    | zero =>
      intro p hp _
      exact hEzero p (hzero p (by simpa using hp))
    | succ n ih =>
      intro p hp hpT
      exact hstep ((n : ℝ) * Δ) (by positivity) ih p (by simpa [Nat.cast_succ, add_mul] using hp) hpT
  intro p hpT
  obtain ⟨n, hn⟩ := exists_nat_gt (p.1 / Δ)
  exact hae p (hind n p ((div_lt_iff₀ hΔ).mp hn).le hpT)

end SBM
