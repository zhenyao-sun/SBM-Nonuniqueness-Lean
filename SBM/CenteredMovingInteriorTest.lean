import SBM.MovingInteriorTestFamily

open Filter MeasureTheory Set
open scoped ContDiff ENat

namespace SBM.SelectionInteriorCutoff

/-- Common bounds for a family of centered moving interior test functions. -/
def CenteredMovingInteriorTestFamily (Cgen : ℝ) : Prop :=
  ∀ {m θ a T : ℝ} (hm : 0 < m) (hθ : 0 ≤ θ)
      (hθ' : 2*θ ≤ 1) (haT : a ≤ T) (hTime : m + (T-a) ≤ 1) (center : ℝ),
    ∃ (ψ ψt : ℝ → ℝ → ℝ) (BD L K R : ℝ),
      Continuous (fun p : ℝ × ℝ => ψ p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ => ψt p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ => deriv (deriv (ψ p.1)) p.2) ∧
      (∀ r, ContDiff ℝ 2 (ψ r)) ∧
      (∀ r x, HasDerivAt (fun v => ψ v x) (ψt r x) r) ∧
      (∀ r x, 0 ≤ ψ r x ∧ ψ r x ≤ 1) ∧
      (∀ r x, |ψt r x| ≤ BD ∧ |deriv (ψ r) x| ≤ L ∧ |deriv (deriv (ψ r)) x| ≤ K) ∧
      (∀ r x, R < |x| → ψ r x = 0 ∧ ψt r x = 0 ∧ deriv (deriv (ψ r)) x = 0) ∧
      (∀ r ∈ Icc a T, ∀ x, ψ r x = movingCutoff interiorCutoffProfile m θ (r-a) (x-center)) ∧
      (∀ r ∈ Icc a T, ∀ x, ψ r x ≠ 0 → |x-center| ≤ 2 * (m+(r-a)) ^ θ) ∧
      (∀ r ∈ Ioc a T, ∀ x,
        |ψt r x + deriv (deriv (ψ r)) x / 2| ≤
          {x : ℝ | (m+(r-a)) ^ θ ≤ |x-center| ∧ |x-center| ≤ 2*(m+(r-a)) ^ θ}.indicator
            (fun _ => Cgen / (m+(r-a))) x)

/-- Translate the moving interior test to an arbitrary deterministic
center. A single constant bounds the generator for all allowed centers,
meshes and evaluation times. -/
theorem exists_centered_moving_interior_test_family :
    ∃ Cgen ≥ (0 : ℝ), CenteredMovingInteriorTestFamily Cgen := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let χ : ℝ → ℝ := interiorCutoffProfile
  have hb : (b : ℝ → ℝ) = χ := rfl
  have hχ : ContDiff ℝ ∞ χ := hb ▸ b.contDiff
  have hχ₁ : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ₂ : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ₁).2
  have hχI : HasCompactSupport χ := hb ▸ b.hasCompactSupport
  obtain ⟨B₁,hB₁⟩ := hχ₁.continuous.abs.bddAbove_range_of_hasCompactSupport (hχI.deriv.abs)
  obtain ⟨B₂,hB₂⟩ := hχ₂.continuous.abs.bddAbove_range_of_hasCompactSupport (hχI.deriv.deriv.abs)
  have h₁ (z : ℝ) : |deriv χ z| ≤ B₁ := hB₁ (mem_range_self z)
  have h₂ (z : ℝ) : |deriv (deriv χ) z| ≤ B₂ := hB₂ (mem_range_self z)
  have h₁₀ := (abs_nonneg _).trans (h₁ 0)
  have h₂₀ := (abs_nonneg _).trans (h₂ 0)
  refine ⟨B₁+B₂/2,by positivity,?_⟩
  intro m θ a T hm hθ hθ' haT hTime center
  obtain ⟨χ',f,d,BD,L,K,R,he,_,_,hIn,hOut,hFc,hDc,hLap,hDiff,hTime',hRange,hDer,_,hSupp,hCut⟩ :=
    exists_moving_interior_test_family hm hθ haT
  subst χ'
  let ψ (r x : ℝ) := f r (x-center)
  let ψt (r x : ℝ) := d r (x-center)
  have h1 (r x : ℝ) : deriv (ψ r) x = deriv (f r) (x-center) := deriv_comp_sub_const (f r) center x
  have h2 (r x : ℝ) : deriv (deriv (ψ r)) x = deriv (deriv (f r)) (x-center) := by
    rw [funext (h1 r)]
    exact deriv_comp_sub_const (deriv (f r)) center x
  have hMap : Continuous (fun p : ℝ × ℝ => (p.1, p.2-center)) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  refine ⟨ψ,ψt,BD,L,K,R+|center|,hFc.comp hMap,hDc.comp hMap,?_,?_,
    fun r x => hTime' r (x-center),fun r x => hRange r (x-center),?_,?_,?_,?_,?_⟩
  · simpa only [h2] using hLap.comp hMap
  · intro r
    exact (hDiff r).comp (contDiff_id.sub contDiff_const)
  · intro r x
    rw [h1,h2]
    exact hDer r (x-center)
  · intro r x hx
    have ht := abs_add_le (x-center) center
    rw [sub_add_cancel] at ht
    have hR : R < |x-center| := by linarith
    rw [h2]
    exact hSupp r (x-center) hR
  · intro r hr x
    exact congrFun (hCut r hr).1 (x-center)
  · intro r hr x hnz
    by_contra! hbad
    apply hnz
    change f r (x-center) = 0
    rw [(hCut r hr).1]
    have hpos : 0 < (m+(r-a)) ^ θ :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hm (sub_nonneg.mpr hr.1)) _
    unfold movingCutoff
    apply hOut
    rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos]
    exact hbad.le
  · intro r hr x
    have he := hCut r ⟨hr.1.le,hr.2⟩
    have hpos : 0 < m+(r-a) := add_pos_of_pos_of_nonneg hm (sub_nonneg.mpr hr.1.le)
    have htop : m+(r-a) ≤ 1 := by linarith [hr.2]
    have h := movingCutoff_generator_le (hχ.differentiable (by simp))
      (fun z hz => hIn z hz.le) (fun z hz => hOut z hz.le) h₁ h₂ hθ hθ' hpos htop
      (y := x-center)
    change |d r (x-center) + deriv (deriv (ψ r)) x / 2| ≤ _
    rw [he.2, h2, he.1]
    simp only [div_eq_mul_inv, one_mul, mul_one, mul_comm _ (2 : ℝ)⁻¹] at h ⊢
    refine h.trans ?_
    by_cases hz : (m+(r-a)) ^ θ ≤ |x-center| ∧ |x-center| ≤ 2*(m+(r-a)) ^ θ
    · simp only [Set.indicator_of_mem (show x-center ∈ {y : ℝ | (m+(r-a)) ^ θ ≤ |y| ∧
          |y| ≤ 2*(m+(r-a)) ^ θ} from hz),
        Set.indicator_of_mem (show x ∈ {x : ℝ | (m+(r-a)) ^ θ ≤ |x-center| ∧
          |x-center| ≤ 2*(m+(r-a)) ^ θ} from hz)]
      exact mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_of_le_one_left h₁₀ hθ') _) (inv_nonneg.mpr hpos.le)
    · simp only [Set.indicator_of_notMem (show x-center ∉ {y : ℝ | (m+(r-a)) ^ θ ≤ |y| ∧
          |y| ≤ 2*(m+(r-a)) ^ θ} from hz),
        Set.indicator_of_notMem (show x ∉ {x : ℝ | (m+(r-a)) ^ θ ≤ |x-center| ∧
          |x-center| ≤ 2*(m+(r-a)) ^ θ} from hz),le_rfl]

end SBM.SelectionInteriorCutoff
