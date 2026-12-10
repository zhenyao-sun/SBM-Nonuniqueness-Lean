import SBM.InfinitePointSourcePrincipalUpperEndpoint
import SBM.OrnsteinUhlenbeckStrictPotentialComparison

open MeasureTheory Filter Set
open scoped Topology NNReal ContDiff InnerProductSpace

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem pointSourceProfile_eq_of_uniform_limit {F G : ℝ → ℝ}
    (hF : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
      ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, F x - u (1, x) ∈ Icc 0 e)
    (hG : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
      ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, G x - u (1, x) ∈ Icc 0 e) :
    F = G := by
  funext x
  apply eq_of_abs_sub_le_all
  intro e he
  obtain ⟨N, hN⟩ := hF e he
  obtain ⟨M, hM⟩ := hG e he
  obtain ⟨u, hu⟩ := exists_isPointSourceLimit (Nat.cast_nonneg (max N M)) 0
  have h₁ := hN (by exact_mod_cast le_max_left N M) hu x
  have h₂ := hM (by exact_mod_cast le_max_right N M) hu x
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

private theorem gaussian_open_measure_pos {S : Set ℝ} (hS : IsOpen S) (hn : S.Nonempty) :
    0 < pointSourceStandardGaussian S := by
  have habs : (volume : Measure ℝ) ≪ pointSourceStandardGaussian :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero
  exact pos_iff_ne_zero.mpr (fun hz => (hS.measure_pos volume hn).ne' (habs hz))

private theorem gaussian_inner_pos {v w : GaussianL2}
    (hv : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < v x)
    (hw : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < w x) : 0 < ⟪v, w⟫_ℝ := by
  rw [L2.inner_def]
  have hp : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < ⟪v x, w x⟫_ℝ := by
    filter_upwards [hv, hw] with x hx hy
    simpa [RCLike.inner_apply] using mul_pos hy hx
  refine (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hx => hx.le)
    (L2.integrable_inner v w)).mpr ?_
  have hm : pointSourceStandardGaussian univ ≤
      pointSourceStandardGaussian (Function.support (fun x => ⟪v x, w x⟫_ℝ)) :=
    measure_mono_ae (hp.mono fun _ hx _ => hx.ne')
  exact (by simp : 0 < pointSourceStandardGaussian univ).trans_le hm

/-- The actual infinite-strength absorption profile has principal exponent
strictly between one half and one. The lower bound uses strict kernel
comparison with half killing and the positive principal eigenvector. -/
theorem exists_pointSourceProfile_principalExponent_between {d : ℝ}
    (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : ContDiff ℝ ∞ F,
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, F x - u (1, x) ∈ Icc 0 e) ∧
      ∃ hFB : (∀ x, F x ∈ Icc 0 C), ∃ ell : ℝ, ell ∈ Ioo (1 / 2) 1 ∧
        ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.continuous.measurable hFB t‖ = Real.exp (-ell * (t : ℝ)) := by
  obtain ⟨C, hC, F, hF, hconv, hFB, ell, hEll, hnorm⟩ :=
    exists_pointSourceProfile_principalExponent_lt_one hd hd'
  obtain ⟨C', _, F', hF', _, hconv', _, ⟨hf, hf', _, _⟩, hdiff⟩ :=
    exists_pointSourceProfile_relative_differential_identities hd hd'
  have hEq : F' = F := pointSourceProfile_eq_of_uniform_limit hconv' hconv
  subst F'
  obtain ⟨_, x, hx⟩ := pointSourceProfile_even_and_exists_pos hconv
  let f (y : ℝ) := F y / heatKernel 1 y
  let u := hf.toLp f
  let G (y : ℝ) := F y / 2
  have hG : Continuous G := hF.continuous.div_const _
  have hGB (y : ℝ) : G y ∈ Icc 0 C :=
    ⟨div_nonneg (hFB y).1 (by norm_num),
      (div_le_self (hFB y).1 (by norm_num : (1 : ℝ) ≤ 2)).trans (hFB y).2⟩
  have hFG (y : ℝ) : G y ≤ F y := div_le_self (hFB y).1 (by norm_num)
  have hstrict : 0 < pointSourceStandardGaussian {y | G y < F y} :=
    gaussian_open_measure_pos (isOpen_lt hG hF.continuous) ⟨x, by dsimp [G]; linarith⟩
  have hfcont : ContDiff ℝ ∞ f := by
    have hπ : ContDiff ℝ ∞ (heatKernel 1) := by
      rw [show heatKernel 1 = (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(y ^ 2) / 2)) from funext fun y => by simp [heatKernel, zero_lt_one]]
      fun_prop
    exact hF.div hπ (fun y => (heatKernel_pos zero_lt_one y).ne')
  have hun : 0 ≤ᵐ[pointSourceStandardGaussian] (u : ℝ → ℝ) :=
    hf.coeFn_toLp.mono fun y hy => by
      have hy' : u y = f y := hy
      rw [hy']
      exact div_nonneg (hFB y).1 (heatKernel_nonneg _ _)
  have hune : u ≠ 0 := by
    intro hu
    have hzero : ∀ᵐ y ∂pointSourceStandardGaussian, f y = 0 := by
      have hh : ⇑u =ᵐ[pointSourceStandardGaussian] f := hf.coeFn_toLp
      rw [hu] at hh
      exact hh.symm.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := pointSourceStandardGaussian))
    have hS := gaussian_open_measure_pos (isOpen_lt continuous_const hfcont.continuous)
      ⟨x, div_pos hx (heatKernel_pos zero_lt_one x)⟩
    have hn : pointSourceStandardGaussian {y | 0 < f y} = 0 := by
      have hne : ∀ᵐ y ∂pointSourceStandardGaussian, ¬ 0 < f y := hzero.mono fun y hy => by simp [hy]
      simpa only [not_not] using ae_iff.mp hne
    exact hS.ne' hn
  let T := ouKilledL2Operator hF.continuous.measurable hFB zero_lt_one
  let TH := ouKilledL2Operator hG.measurable hGB zero_lt_one
  have hhalf : TH u = Real.exp (-(1 / 2 : ℝ)) • u := by
    have hh := ouKilledL2Semigroup_eigenvector_of_smooth_profile hG hGB hfcont hf hf'
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (fun y => (hdiff y).1) (1 : ℝ≥0)
    rw [ouKilledL2Semigroup_of_pos hG.measurable hGB (by norm_num : 0 < ((1 : ℝ≥0) : ℝ))] at hh
    simpa only [NNReal.coe_one, mul_one] using hh
  obtain ⟨v, _, he, hp⟩ :=
    exists_ouKilledL2Operator_positive_top_eigenvector hF.continuous.measurable hFB zero_lt_one
  have heig : T v = ‖T‖ • v := he
  have hcmp := ouKilledL2Operator_lt_ae_of_strictPotential
    hF.continuous.measurable hG.measurable hFB hGB hFG hstrict zero_lt_one hune hun
  have hp' : ∀ᵐ x ∂pointSourceStandardGaussian, 0 < (TH u - T u) x := by
    filter_upwards [hcmp, Lp.coeFn_sub (TH u) (T u)] with y hy heq
    rw [heq, Pi.sub_apply]
    exact sub_pos.mpr hy
  have hpos := gaussian_inner_pos hp' hp
  have hsym := (isSelfAdjoint_ouKilledL2Operator hF.continuous.measurable hFB zero_lt_one).isSymmetric u v
  change ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ at hsym
  rw [inner_sub_left, hhalf, hsym, heig, real_inner_smul_left, real_inner_smul_right, ← sub_mul] at hpos
  have hin : 0 ≤ ⟪u, v⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hun, hp] with y hu₀ hv₀
    simpa [RCLike.inner_apply] using mul_nonneg hv₀.le hu₀
  have hlt : ‖T‖ < Real.exp (-(1 / 2 : ℝ)) := sub_pos.mp (pos_of_mul_pos_left hpos hin)
  have hnorm₁ : ‖T‖ = Real.exp (-ell) := by
    have h := hnorm 1
    rw [ouKilledL2Semigroup_of_pos hF.continuous.measurable hFB (by norm_num : 0 < ((1 : ℝ≥0) : ℝ))] at h
    simpa only [NNReal.coe_one, mul_one] using h
  rw [hnorm₁, Real.exp_lt_exp] at hlt
  exact ⟨C, hC, F, hF, hconv, hFB, ell, ⟨by linarith, hEll.2⟩, hnorm⟩

end SBM
