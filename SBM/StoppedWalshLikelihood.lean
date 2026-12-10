import SBM.WalshStoppedProcess
import SBM.TiltedMartingale

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

/-- The affine density associated with a stopped Walsh coordinate has
mean one and the corresponding stopped process as its conditional
density through the terminal time. -/
theorem WhiteNoise.exists_stopped_affine_likelihood_at_end
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t) {τ : Ω → ℝ}
    (hτ : IsStoppingTime F.filtration τ) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hτs : ∀ ω, s ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hY₀ : Y s =ᵐ[P] 0) (a : ℝ)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ 1 + a * Y (τ ω) ω) :
    ∃ L : Ω → ℝ, Measurable[F.filtration T] L ∧ Integrable L P ∧ (∀ ω, 0 ≤ L ω) ∧
      (∫ ω, L ω ∂P) = 1 ∧ (L =ᵐ[P] fun ω => 1 + a * Y (τ ω) ω) ∧
      ∀ t ≤ T, P[L | F.filtration t] =ᵐ[P] fun ω => 1 + a * Y (min t (τ ω)) ω := by
  let k := g.restrict {z | z.2.1 ≤ τ z.1}
    (F.predictable_throughStoppingTime hτ (fun ω => hs.trans (hτs ω)))
  obtain ⟨Z, hZm, hZe, _⟩ := W.exists_continuous_walshProcess k
  have hpath (t : ℝ) : Z t =ᵐ[P] fun ω => Y (min t (τ ω)) ω :=
    (hZe t).trans (W.walshProcess_stopped_ae_eq hτ (fun ω => hs.trans (hτs ω)) g Y hYc hYe t)
  let U (t : ℝ) (ω : Ω) := 1 + a * W.walshProcess k t ω
  have hM : Martingale U F.filtration P := by
    simpa only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (martingale_const F.filtration P (1 : ℝ)).add ((W.walshProcess_martingale k).smul a)
  let D (t : ℝ) (ω : Ω) := 1 + a * Z t ω
  have hDU (t : ℝ) : D t =ᵐ[P] U t :=
    (hZe t).mono fun _ h => congrArg (fun z => 1 + a * z) h
  let L (ω : Ω) := max 0 (D T ω)
  have hL : L =ᵐ[P] D T := by
    filter_upwards [hpos, hpath T] with ω hp hω
    have heq : D T ω = 1 + a * Y (τ ω) ω := by
      change 1 + a * Z T ω = _
      rw [hω, min_eq_right (hτT ω)]
    simp only [L, heq, max_eq_right hp]
  have hi : Integrable L P := (hM.integrable T).congr ((hL.trans (hDU T)).symm)
  have hLm : Measurable[F.filtration T] L := by
    have hm := (hZm T (hs.trans hsT)).const_mul a
    exact measurable_const.max (measurable_const.add hm)
  have hcond (t : ℝ) (ht : t ≤ T) :
      P[L | F.filtration t] =ᵐ[P] fun ω => 1 + a * Y (min t (τ ω)) ω := by
    refine (condExp_congr_ae (hL.trans (hDU T))).trans ((hM.condExp_ae_eq ht).trans ?_)
    refine (hDU t).symm.trans ?_
    exact (hpath t).mono fun ω he => congrArg (fun z => 1 + a * z) he
  have hnorm : (∫ ω, L ω ∂P) = 1 := by
    rw [← integral_condExp (F.filtration.le s)]
    calc
      _ = ∫ ω, (1 : ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [hcond s hsT, hY₀] with ω hω h₀
        rw [hω, min_eq_left (hτs ω)]
        change Y s ω = 0 at h₀
        rw [h₀, mul_zero, add_zero]
      _ = 1 := by simp [measureReal_def]
  refine ⟨L, hLm, hi, fun ω => le_max_left _ _, hnorm, hL.trans ?_, hcond⟩
  filter_upwards [hpath T] with ω hω
  change 1 + a * Z T ω = _
  rw [hω, min_eq_right (hτT ω)]

theorem WhiteNoise.exists_stopped_affine_likelihood
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t) {τ : Ω → ℝ}
    (hτ : IsStoppingTime F.filtration τ) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hτs : ∀ ω, s ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hY₀ : Y s =ᵐ[P] 0) (a : ℝ)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ 1 + a * Y (τ ω) ω) :
    ∃ L : Ω → ℝ, Measurable L ∧ Integrable L P ∧ (∀ ω, 0 ≤ L ω) ∧
      (∫ ω, L ω ∂P) = 1 ∧ (L =ᵐ[P] fun ω => 1 + a * Y (τ ω) ω) ∧
      ∀ t ≤ T, P[L | F.filtration t] =ᵐ[P] fun ω => 1 + a * Y (min t (τ ω)) ω := by
  obtain ⟨L, hLm, hLi, hL₀, hnorm, hL, hcond⟩ :=
    W.exists_stopped_affine_likelihood_at_end g Y hYc hYe hτ hs hsT hτs hτT hY₀ a hpos
  exact ⟨L, hLm.mono (F.filtration.le T) le_rfl, hLi, hL₀, hnorm, hL, hcond⟩

end SBM
