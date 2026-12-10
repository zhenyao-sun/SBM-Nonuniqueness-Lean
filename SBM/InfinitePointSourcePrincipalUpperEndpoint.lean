import SBM.InfinitePointSourceProfileSemigroupIdentities
import SBM.InfinitePointSourceProfileParity
import SBM.OrnsteinUhlenbeckPrincipalExponent

open MeasureTheory Filter Set
open scoped Topology NNReal ContDiff

namespace SBM

private theorem continuous_gaussian_nonneg_of_ae {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᵐ x ∂pointSourceStandardGaussian, 0 ≤ f x) (x : ℝ) : 0 ≤ f x := by
  have hm : (volume : Measure ℝ) ≪ pointSourceStandardGaussian :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hv := h.filter_mono hm.ae_le
  by_contra! hx
  rw [ae_iff] at hv
  simp only [not_le] at hv
  exact ((isOpen_lt hf continuous_const).measure_pos volume ⟨x, hx⟩).ne' hv

private theorem deriv_pointSourceProfile_changesSign {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (heven : ∀ x, F (-x) = F x) (hpos : ∃ x, 0 < F x)
    {C d : ℝ} (hd : 0 < d) (hbound : ∀ x, F x ≤ C * Real.exp (-d * x ^ 2)) :
    (∃ x, 0 < deriv F x) ∧ ∃ x, deriv F x < 0 := by
  have hdF := hF.differentiable (by simp)
  have hn : ∃ x, deriv F x ≠ 0 := by
    by_contra! h
    obtain ⟨y, hy⟩ := hpos
    have hi (x : ℝ) : F x = F y := is_const_of_deriv_eq_zero hdF h x y
    have htail : Tendsto (fun x : ℝ => C * Real.exp (-d * x ^ 2)) atTop (𝓝 0) := by
      have hExp := Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hd))
      simpa only [mul_zero] using hExp.const_mul C
    have hle : F y ≤ 0 := ge_of_tendsto htail (Eventually.of_forall fun x => hi x ▸ hbound x)
    exact hy.not_ge hle
  obtain ⟨x, hx⟩ := hn
  have hodd : deriv F (-x) = -deriv F x := by
    have h := (hdF (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    change HasDerivAt (fun y => F (-y)) (deriv F (-x) * (-1 : ℝ)) x at h
    simp_rw [heven] at h
    have h' := h.deriv
    linarith
  rcases lt_or_gt_of_ne hx with hx | hx
  · exact ⟨⟨-x, by linarith⟩, x, hx⟩
  · exact ⟨⟨x, hx⟩, -x, by linarith⟩

/-- The odd relative derivative has eigenvalue (e^{-1}) at time one and
changes sign. The full-killing principal exponent is therefore strictly
less than one. -/
theorem exists_pointSourceProfile_principalExponent_lt_one {d : ℝ}
    (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : ContDiff ℝ ∞ F,
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, F x - u (1, x) ∈ Icc 0 e) ∧
      ∃ hFB : (∀ x, F x ∈ Icc 0 C), ∃ ell : ℝ, ell ∈ Ico 0 1 ∧
        ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.continuous.measurable hFB t‖ = Real.exp (-ell * (t : ℝ)) := by
  obtain ⟨C, hC, F, hF, hbar, hconv, _, hFB, _, _, hg, hsem⟩ :=
    exists_pointSourceProfile_relative_semigroup_identities hd hd'
  obtain ⟨hEven, hPos⟩ := pointSourceProfile_even_and_exists_pos hconv
  obtain ⟨⟨x, hx⟩, y, hy⟩ :=
    deriv_pointSourceProfile_changesSign hF hEven hPos (by linarith) (fun z => (hbar z).2)
  let g (z : ℝ) := deriv F z / heatKernel 1 z
  let G := hg.toLp g
  have hc : Continuous g := ((contDiff_infty_iff_deriv.mp hF).2.continuous).div
    (continuous_heatKernel zero_lt_one) (fun z => (heatKernel_pos zero_lt_one z).ne')
  have hneg : ¬ (∀ᵐ z ∂pointSourceStandardGaussian, 0 ≤ G z) := by
    intro h
    have hh := (h.and hg.coeFn_toLp).mono fun z hz => by
      have hgz : G z = g z := hz.2
      exact hgz ▸ hz.1
    exact (div_neg_of_neg_of_pos hy (heatKernel_pos zero_lt_one y)).not_ge
      (continuous_gaussian_nonneg_of_ae hc hh y)
  have hpos : ¬ (∀ᵐ z ∂pointSourceStandardGaussian, G z ≤ 0) := by
    intro h
    have hh : ∀ᵐ z ∂pointSourceStandardGaussian, 0 ≤ -g z := by
      filter_upwards [h, hg.coeFn_toLp] with z hz hgz
      have hgz' : G z = g z := hgz
      exact neg_nonneg.mpr (hgz' ▸ hz)
    exact (neg_neg_of_pos (div_pos hx (heatKernel_pos zero_lt_one x))).not_ge
      (continuous_gaussian_nonneg_of_ae hc.neg hh x)
  let S := ouKilledL2Semigroup hF.continuous.measurable hFB
  have hs : S 1 = ouKilledL2Operator hF.continuous.measurable hFB zero_lt_one :=
    ouKilledL2Semigroup_of_pos hF.continuous.measurable hFB (by norm_num)
  have heg : S 1 G = Real.exp (-1) • G := by simpa only [NNReal.coe_one, mul_one] using (hsem 1).2
  rw [hs] at heg
  have hlt := ouKilledL2Operator_eigenvalue_lt_top_of_changesSign
    hF.continuous.measurable hFB zero_lt_one heg hpos hneg
  have hlt' : Real.exp (-1) < ‖S 1‖ := hs.symm ▸ hlt
  obtain ⟨ell, hell, _, _, _, _, hspec⟩ :=
    exists_ouKilledL2Semigroup_principalExponent hF.continuous.measurable hFB
  have hnorm : ‖S 1‖ = Real.exp (-ell) := by simpa only [NNReal.coe_one, mul_one] using (hspec 1).1
  rw [hnorm, Real.exp_lt_exp] at hlt'
  exact ⟨C, hC, F, hF, hconv, hFB, ell, ⟨hell, by linarith⟩, fun t => (hspec t).1⟩

end SBM
