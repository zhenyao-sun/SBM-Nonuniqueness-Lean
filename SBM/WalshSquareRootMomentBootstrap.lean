import SBM.WalshEvenPredictableDensity

open MeasureTheory
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- A square-root coefficient at order `2 * m` uses only the order-`m`
norm of the field. Here the deterministic multiplier may be a heat
kernel or a difference of two kernels. -/
theorem eLpNorm_even_sqrt_sq_le_halfOrder (m : ℕ) (f : Ω → ℝ) :
    eLpNorm (fun ω ↦ Real.sqrt (f ω)) ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 ≤
      eLpNorm f (m : ℝ≥0∞) P := by
  have h₁ : eLpNorm (fun ω ↦ Real.sqrt (f ω)) ((2 * m : ℕ) : ℝ≥0∞) P ≤
      eLpNorm (fun ω ↦ ‖f ω‖ ^ (1 / 2 : ℝ)) ((2 * m : ℕ) : ℝ≥0∞) P := by
    apply eLpNorm_mono
    intro ω
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    exact Real.sqrt_le_sqrt (le_abs_self _)
  refine (pow_le_pow_left' h₁ 2).trans_eq ?_
  rw [eLpNorm_norm_rpow f (by norm_num : (0 : ℝ) < 1 / 2), ← ENNReal.rpow_mul_natCast]
  have hp : ((2 * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = (m : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞), mul_assoc, ← ENNReal.ofReal_ofNat (n := 2)]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hp, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]

omit [IsProbabilityMeasure P] in
/-- Uniform pointwise moments of order `m` control the mixed energy of the
space-time multiplier times the square-root coefficient at order `2 * m`. -/
theorem walshMixedEnergy_even_mul_sqrt_le {m : ℕ}
    (K : SpaceTime → ℝ) (u : Ω × SpaceTime → ℝ) {C : ℝ≥0∞} (hCfin : C ≠ ⊤)
    (hC : ∀ᵐ z ∂intensity, K z ≠ 0 → eLpNorm (fun ω ↦ u (ω, z)) (m : ℝ≥0∞) P ≤ C) :
    walshMixedEnergy ((2 * m : ℕ) : ℝ≥0∞) P (fun z ↦ K z.2 * Real.sqrt (u z)) ≤
      C * (∫⁻ z, ‖K z‖ₑ ^ (2 : ℕ) ∂intensity) := by
  rw [walshMixedEnergy, ← lintegral_const_mul' _ _ hCfin]
  refine lintegral_mono_ae ?_
  filter_upwards [hC] with z hz
  change eLpNorm (K z • (fun ω ↦ Real.sqrt (u (ω, z)))) ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 ≤ _
  rw [eLpNorm_const_smul, mul_pow, mul_comm C]
  by_cases hk : K z = 0
  · simp [hk]
  · exact mul_le_mul_left' ((eLpNorm_even_sqrt_sq_le_halfOrder m _).trans (hz hk)) _

/-- A square-root Walsh integral gains the factor of two in the moment
order for every deterministic multiplier of finite squared energy. -/
theorem WhiteNoise.walshIntegral_memLp_even_of_squareRoot (W : WhiteNoise F)
    {m : ℕ} (hm : 0 < m) (g : PredictableL2 F) (K : SpaceTime → ℝ) (u : Ω × SpaceTime → ℝ)
    (hg : g.val = fun z ↦ K z.2 * Real.sqrt (u z)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hu : ∀ᵐ z ∂intensity, K z ≠ 0 → eLpNorm (fun ω ↦ u (ω, z)) (m : ℝ≥0∞) P ≤ C)
    (hK : (∫⁻ z, ‖K z‖ₑ ^ (2 : ℕ) ∂intensity) ≠ ⊤) :
    MemLp (W.walshIntegral.integral g : Ω → ℝ) ((2 * m : ℕ) : ℝ≥0∞) P ∧
      eLpNorm (W.walshIntegral.integral g : Ω → ℝ) ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 ≤
        ENNReal.ofReal (gaussianEvenStepConstant m) *
          (C * (∫⁻ z, ‖K z‖ₑ ^ (2 : ℕ) ∂intensity)) := by
  have he := walshMixedEnergy_even_mul_sqrt_le (m := m) K u hC hu
  rw [← hg] at he
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hK) he
  obtain ⟨h, hle⟩ := W.walshIntegral_memLp_even_of_mixed hm g hfin
  exact ⟨h, hle.trans (mul_le_mul_left' he _)⟩


/-- Apply the same even-order estimate to the difference of two Walsh
integrals with a common square-root coefficient. -/
theorem WhiteNoise.walshIntegral_even_sq_sub_of_squareRoot (W : WhiteNoise F)
    {m : ℕ} (hm : 0 < m) (g h : PredictableL2 F) (K L : SpaceTime → ℝ)
    (u : Ω × SpaceTime → ℝ)
    (hg : g.val = fun z ↦ K z.2 * Real.sqrt (u z))
    (hh : h.val = fun z ↦ L z.2 * Real.sqrt (u z))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hu : ∀ᵐ z ∂intensity, K z - L z ≠ 0 →
      eLpNorm (fun ω ↦ u (ω, z)) (m : ℝ≥0∞) P ≤ C)
    (hKL : (∫⁻ z, ‖K z - L z‖ₑ ^ (2 : ℕ) ∂intensity) ≠ ⊤) :
    eLpNorm ((W.walshIntegral.integral g : Ω → ℝ) -
      (W.walshIntegral.integral h : Ω → ℝ)) ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 ≤
      ENNReal.ofReal (gaussianEvenStepConstant m) *
        (C * (∫⁻ z, ‖K z - L z‖ₑ ^ (2 : ℕ) ∂intensity)) := by
  let k : PredictableL2 F := ⟨g.val - h.val, g.predictable.sub h.predictable,
    g.squareIntegrable.sub h.squareIntegrable⟩
  have hk : k.val = fun z ↦ (K z.2 - L z.2) * Real.sqrt (u z) := by
    change g.val - h.val = _
    rw [hg, hh]
    funext z
    simp only [Pi.sub_apply, sub_mul]
  have he : W.walshIntegral.integral k = W.walshIntegral.integral g - W.walshIntegral.integral h := by
    simpa [sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) g h k
      (ae_of_all _ fun z ↦ by simp [k, sub_eq_add_neg])
  have hb := (W.walshIntegral_memLp_even_of_squareRoot hm k (K - L) u hk hC hu hKL).2
  rw [he, eLpNorm_congr_ae (Lp.coeFn_sub _ _)] at hb
  exact hb

/-- Uniform first moments bootstrap to a uniform bound in every finite
norm for a family with a square-root mild equation and uniformly bounded
deterministic terms and kernel energies. The sections of the driving field
come from the same family or vanish. -/
theorem WhiteNoise.exists_uniform_eLpNorm_of_squareRoot_mild (W : WhiteNoise F)
    {ι : Type*} (X : ι → Ω → ℝ) (u : Ω × SpaceTime → ℝ)
    (K : ι → SpaceTime → ℝ) (d : ι → ℝ)
    {D M : ℝ≥0∞} (hD : D ≠ ⊤) (hM : M ≠ ⊤)
    (hdet : ∀ i, ‖d i‖ₑ ≤ D)
    (henergy : ∀ i, (∫⁻ z, ‖K i z‖ₑ ^ (2 : ℕ) ∂intensity) ≤ M)
    (hsections : ∀ i, ∀ᵐ z ∂intensity, K i z ≠ 0 →
      (∃ j, (fun ω ↦ u (ω, z)) =ᵐ[P] X j) ∨
      (fun ω ↦ u (ω, z)) =ᵐ[P] 0)
    (hmild : ∀ i, ∃ g : PredictableL2 F, (g.val = fun z ↦ K i z.2 * Real.sqrt (u z)) ∧
      X i =ᵐ[P] fun ω ↦ d i + W.walshIntegral.integral g ω)
    (hfirst : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, eLpNorm (X i) 1 P ≤ C)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, MemLp (X i) p P ∧ eLpNorm (X i) p P ≤ C := by
  have hXm (i : ι) : AEStronglyMeasurable (X i) P := by
    obtain ⟨g, _, h⟩ := hmild i
    exact (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable
      (W.walshIntegral.integral g))).congr h.symm
  have hstep (m : ℕ) (hm : 0 < m) {C : ℝ≥0∞} (hC : C ≠ ⊤)
      (h : ∀ i, eLpNorm (X i) (m : ℝ≥0∞) P ≤ C) :
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ i, eLpNorm (X i) ((2 * m : ℕ) : ℝ≥0∞) P ≤ B := by
    let A := ENNReal.ofReal (gaussianEvenStepConstant m) * (C * M)
    have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hC hM)
    refine ⟨D + A ^ (2 : ℝ)⁻¹,
      ENNReal.add_ne_top.mpr ⟨hD, ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA⟩, fun i ↦ ?_⟩
    obtain ⟨g, hval, heq⟩ := hmild i
    have hu : ∀ᵐ z ∂intensity, K i z ≠ 0 → eLpNorm (fun ω ↦ u (ω, z)) (m : ℝ≥0∞) P ≤ C := by
      filter_upwards [hsections i] with z hz
      intro hk
      rcases hz hk with ⟨j, hj⟩ | hz
      · rw [eLpNorm_congr_ae hj]
        exact h j
      · simp [eLpNorm_congr_ae hz]
    obtain ⟨hLp, hnorm⟩ := W.walshIntegral_memLp_even_of_squareRoot hm g (K i) u
      hval hC hu (ne_top_of_le_ne_top hM (henergy i))
    have hI : eLpNorm (W.walshIntegral.integral g : Ω → ℝ) ((2 * m : ℕ) : ℝ≥0∞) P ≤
        A ^ (2 : ℝ)⁻¹ :=
      (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).2
        (by simpa only [ENNReal.rpow_ofNat] using
          hnorm.trans (mul_le_mul_left' (mul_le_mul_left' (henergy i) C) _))
    rw [eLpNorm_congr_ae heq]
    refine (eLpNorm_add_le aestronglyMeasurable_const hLp.1 (by exact_mod_cast (show 1 ≤ 2 * m by omega))).trans ?_
    have hn : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 2 * m ≠ 0 by omega)
    rw [eLpNorm_const _ hn (IsProbabilityMeasure.ne_zero P)]
    simpa using add_le_add (hdet i) hI
  have hpow (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, eLpNorm (X i) ((2 ^ n : ℕ) : ℝ≥0∞) P ≤ C := by
    induction n with
    | zero => simpa using hfirst
    | succ n ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      rw [pow_succ']
      exact hstep (2 ^ n) (by positivity) hC hbound
  obtain ⟨N, hN⟩ := exists_nat_ge p.toReal
  obtain ⟨C, hC, hb⟩ := hpow N
  have hN₂ : N ≤ 2 ^ N := N.lt_two_pow_self.le
  have hpN : p ≤ ((2 ^ N : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hN.trans (by exact_mod_cast hN₂))
  refine ⟨C, hC, fun i ↦ ?_⟩
  have h := (eLpNorm_le_eLpNorm_of_exponent_le hpN (hXm i)).trans (hb i)
  exact ⟨⟨hXm i, h.trans_lt (lt_top_iff_ne_top.mpr hC)⟩, h⟩

end SBM
