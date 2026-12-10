import SBM.InfinitePointSourceProfileDecay
import SBM.OrnsteinUhlenbeckFreeGenerator

open MeasureTheory Set
open scoped ContDiff

namespace SBM

private theorem deriv_relativeProfile {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun y => f y / heatKernel 1 y) x = (deriv f x + x * f x) / heatKernel 1 x := by
  have hp := (heatKernel_pos zero_lt_one x).ne'
  have h := ((hf x).hasDerivAt.div (hasDerivAt_heatKernel zero_lt_one x) hp).deriv
  change deriv (fun y => f y / heatKernel 1 y) x = _ at h
  rw [h]
  simp only [div_one]
  field_simp [hp]
  ring

/-- Conjugating the OU differential expression by the standard Gaussian
density gives the exact outward-drift expression on the numerator. -/
theorem ouFreeDifferential_relativeProfile {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : ℝ) : ouFreeDifferential (fun y => f y / heatKernel 1 y) x =
      (deriv (deriv f) x + x * deriv f x + f x) / (2 * heatKernel 1 x) := by
  have hd := hf.differentiable (by norm_num)
  have hd' := (((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).differentiable (by norm_num)
  let g (y : ℝ) := deriv f y + y * f y
  have hD (y : ℝ) : HasDerivAt g (deriv (deriv f) y + (f y + y * deriv f y)) y := by
    simpa only [g, id_eq, one_mul] using
      ((hd' y).hasDerivAt.add ((hasDerivAt_id y).mul (hd y).hasDerivAt))
  have hg : Differentiable ℝ g := fun y => (hD y).differentiableAt
  have he : deriv (fun y => f y / heatKernel 1 y) = fun y => g y / heatKernel 1 y :=
    funext (deriv_relativeProfile hd)
  rw [ouFreeDifferential, iteratedDeriv_succ, iteratedDeriv_one, he, deriv_relativeProfile hg, (hD x).deriv]
  dsimp only [g]
  field_simp [(heatKernel_pos zero_lt_one x).ne']
  ring

/-- The nonlinear profile yields the differential eigenfunction identities
at half killing and full killing, with the archived normalizations. -/
theorem pointSourceProfile_relative_differential_identities {F : ℝ → ℝ} (hf : ContDiff ℝ 2 F)
    (hode : ∀ x, deriv (deriv F) x + x * deriv F x + 2 * F x - F x ^ 2 = 0) (x : ℝ) :
    ouFreeDifferential (fun y => F y / heatKernel 1 y) x -
        (F x / 2) * (F x / heatKernel 1 x) = -(1 / 2 : ℝ) * (F x / heatKernel 1 x) ∧
    ouFreeDifferential (fun y => deriv F y / heatKernel 1 y) x -
        F x * (deriv F x / heatKernel 1 x) = -(deriv F x / heatKernel 1 x) := by
  have hsmooth := contDiff_infty_of_pointSourceProfile_ode hf hode
  have h₂ : ContDiff ℝ 2 (deriv F) :=
    (contDiff_infty.mp (contDiff_infty_iff_deriv.mp hsmooth).2) 2
  constructor
  · rw [ouFreeDifferential_relativeProfile hf]
    field_simp [(heatKernel_pos zero_lt_one x).ne']
    linarith [hode x]
  · have h₁ := hf.differentiable (by norm_num)
    have hD₁ := h₂.differentiable (by norm_num)
    have hD₂ := (((contDiff_succ_iff_deriv (n := 1)).mp h₂).2.2).differentiable (by norm_num)
    have hd : HasDerivAt (fun y => deriv (deriv F) y + y * deriv F y + 2 * F y - F y ^ 2)
        (deriv (deriv (deriv F)) x + (deriv F x + x * deriv (deriv F) x) +
          2 * deriv F x - 2 * F x * deriv F x) x := by
      convert ((((hD₂ x).hasDerivAt.add ((hasDerivAt_id x).mul (hD₁ x).hasDerivAt)).add
        ((h₁ x).hasDerivAt.const_mul (2 : ℝ))).sub ((h₁ x).hasDerivAt.pow 2)) using 1
      simp
    have he : (fun y => deriv (deriv F) y + y * deriv F y + 2 * F y - F y ^ 2) =
        (fun _ => (0 : ℝ)) := funext hode
    rw [he] at hd
    have hz := hd.unique (hasDerivAt_const x (0 : ℝ))
    rw [ouFreeDifferential_relativeProfile h₂]
    field_simp [(heatKernel_pos zero_lt_one x).ne']
    linarith

/-- The uniform infinite-strength point-source limit supplies smooth
relative profile tests with the exact killed differential identities and
the Gaussian integrability required for the cutoff step. -/
theorem exists_pointSourceProfile_relative_differential_identities {d : ℝ}
    (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ C * Real.exp (-d * x ^ 2)) ∧
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → ∀ x, F x - u (1, x) ∈ Icc 0 e) ∧
      (∀ x, deriv (deriv F) x + x * deriv F x + 2 * F x - F x ^ 2 = 0) ∧
      (let f := fun x => F x / heatKernel 1 x
       let g := fun x => deriv F x / heatKernel 1 x
       (MemLp f 2 pointSourceStandardGaussian ∧ MemLp (deriv f) 2 pointSourceStandardGaussian ∧
        MemLp g 2 pointSourceStandardGaussian ∧ MemLp (deriv g) 2 pointSourceStandardGaussian) ∧
        ∀ x, ouFreeDifferential f x - (F x / 2) * f x = -(1 / 2 : ℝ) * f x ∧
          ouFreeDifferential g x - F x * g x = -g x) := by
  have hd₀ : 0 < d := by linarith
  obtain ⟨C, hC, F, h₂, hbar, hconv, hode⟩ := exists_pointSourceProfile_ode hd₀ hd'
  exact ⟨C, hC, F, contDiff_infty_of_pointSourceProfile_ode h₂ hode, hbar, hconv, hode,
    memLp_relativePointSourceProfile_and_derivatives h₂ hC.le hd hd'.le hbar hode,
    pointSourceProfile_relative_differential_identities h₂ hode⟩

end SBM
