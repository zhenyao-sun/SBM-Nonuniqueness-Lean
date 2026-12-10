import SBM.BackwardAbsorptionEnvelope
import SBM.SelectionFinitePointMild

open MeasureTheory Set Filter Topology
open SBM.SelectionFinitePointMild

namespace SBM

private theorem hasDerivAt_deriv_heatKernel'' {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (deriv (heatKernel ε))
      ((x ^ 2 / ε ^ 2 - 1 / ε) * heatKernel ε x) x := by
  have h := (((hasDerivAt_id x).neg.div_const ε).mul (hasDerivAt_heatKernel hε x))
  have he : deriv (heatKernel ε) = fun x => -x / ε * heatKernel ε x := by
    funext x
    rw [deriv_heatKernel hε]
    ring
  rw [he]
  convert h using 1
  simp only [Pi.neg_apply, id_eq]
  field_simp [hε.ne']
  ring

private theorem abs_deriv_deriv_heatKernel_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |deriv (deriv (heatKernel ε)) x| ≤ (3 / ε) * heatKernel ε 0 := by
  have hπ : 0 ≤ heatKernel ε 0 := heatKernel_nonneg _ _
  have h := (hasDerivAt_deriv_heatKernel'' hε x).deriv
  rw [h, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
  have hW : x ^ 2 * heatKernel ε x ≤ 2 * ε * heatKernel ε 0 := by
    let a := x ^ 2 / (2 * ε)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have ha' : a * Real.exp (-a) ≤ 1 := by
      have he : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      have hle := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-a))
      simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using hle
    have hScale : heatKernel ε x = heatKernel ε 0 * Real.exp (-a) := by
      simp [heatKernel, hε, a, neg_div]
    rw [hScale]
    have hX : x ^ 2 = 2 * ε * a := by dsimp [a]; field_simp
    rw [hX]
    calc
      _ = (2 * ε * heatKernel ε 0) * (a * Real.exp (-a)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ha' (by positivity)).trans_eq (mul_one _)
  refine mul_le_mul_of_nonneg_right (abs_sub _ _) (heatKernel_nonneg _ _) |>.trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / ε ^ 2), abs_of_nonneg (by positivity : 0 ≤ 1 / ε),
    add_mul]
  have h₁ : x ^ 2 / ε ^ 2 * heatKernel ε x ≤ (2 / ε) * heatKernel ε 0 := by
    have hdiv := div_le_div_of_nonneg_right hW (by positivity : 0 ≤ ε ^ 2)
    convert hdiv using 1 <;> field_simp [hε.ne']
  have h₂ := mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hε x)
    (by positivity : 0 ≤ 1 / ε)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem heatKernel_spatial_contDiff_two {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (heatKernel ε) := by
  unfold heatKernel
  simp only [if_pos hε]
  fun_prop

theorem heatKernel_sub_exp_envelope {ε : ℝ} (hε : 0 < ε) (z x : ℝ) :
    heatKernel ε (x - z) ≤ (heatKernel ε 0 * Real.exp (ε / 2 + |z|)) * Real.exp (-|x|) := by
  have ht : |x| ≤ |x - z| + |z| := by
    have h := abs_add_le (x - z) z
    rwa [sub_add_cancel] at h
  have hs : |x - z| ≤ (x - z) ^ 2 / (2 * ε) + ε / 2 := by
    have h : |x - z| * (2 * ε) ≤ (x - z) ^ 2 + ε ^ 2 := by
      nlinarith [sq_nonneg (|x - z| - ε), sq_abs (x - z)]
    calc
      _ ≤ ((x - z) ^ 2 + ε ^ 2) / (2 * ε) := (le_div_iff₀ (by positivity)).mpr h
      _ = _ := by field_simp
  have he : -((x - z) ^ 2 / (2 * ε)) ≤ ε / 2 + |z| + -|x| := by linarith only [ht, hs]
  calc
    _ = heatKernel ε 0 * Real.exp (-((x - z) ^ 2 / (2 * ε))) := by simp [heatKernel, hε, neg_div]
    _ ≤ heatKernel ε 0 * Real.exp (ε / 2 + |z| + -|x|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (heatKernel_nonneg _ _)
    _ = _ := by rw [Real.exp_add, mul_assoc]

/-- Each concrete Gaussian regularization of the finite atomic
absorption flow has the same backward test and a spatial envelope
needed for the actual conditional Laplace law. -/
theorem SelectionFinitePointMild.IsRegularizedFinitePoints.backward_test {ι : Type*} [Fintype ι]
    {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : IsRegularizedFinitePoints m z ε u)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ M C, 0 ≤ C ∧ BackwardAbsorptionLogLaplaceTest (finiteHeat m z ε) (backwardAbsorptionTest T u) T M ∧
      ∀ s ∈ Icc 0 T, ∀ x, backwardAbsorptionTest T u (s, x) ≤ C * Real.exp (-|x|) := by
  let f := finiteHeat m z ε
  let M := (∑ i, m i) * heatKernel ε 0
  have hf₀ (x : ℝ) : 0 ≤ f x := finiteHeat_nonneg hm ε x
  have hfM (x : ℝ) : f x ≤ M := finiteHeat_le_zero (z := z) hm hε x
  have hf₂ : ContDiff ℝ 2 f := by
    unfold f finiteHeat
    exact ContDiff.sum fun i _ => contDiff_const.mul
      ((heatKernel_spatial_contDiff_two hε).comp (contDiff_id.sub contDiff_const))
  have hD1 (i : ι) (x : ℝ) :
      HasDerivAt (fun x => m i * heatKernel ε (x - z i))
        (m i * deriv (heatKernel ε) (x - z i)) x := by
    have hHas := ((hasDerivAt_heatKernel hε (x - z i)).comp x ((hasDerivAt_id x).sub_const (z i))).const_mul (m i)
    simpa only [Function.comp_apply, id_eq, mul_one, deriv_heatKernel hε] using hHas
  have hD2 (i : ι) (x : ℝ) :
      HasDerivAt (fun x => m i * deriv (heatKernel ε) (x - z i))
        (m i * deriv (deriv (heatKernel ε)) (x - z i)) x := by
    have hHas := ((hasDerivAt_deriv_heatKernel'' hε (x - z i)).comp x ((hasDerivAt_id x).sub_const (z i))).const_mul (m i)
    simpa only [Function.comp_apply, id_eq, mul_one, (hasDerivAt_deriv_heatKernel'' hε _).deriv] using hHas
  have hDf (x : ℝ) : deriv f x = ∑ i, m i * deriv (heatKernel ε) (x - z i) :=
    (HasDerivAt.fun_sum fun i _ => hD1 i x).deriv
  have hDDf (x : ℝ) : deriv (deriv f) x = ∑ i, m i * deriv (deriv (heatKernel ε)) (x - z i) := by
    rw [funext hDf]
    exact (HasDerivAt.fun_sum fun i _ => hD2 i x).deriv
  have hv (s : ℝ) (hs : 0 ≤ s) (x : ℝ) : u (s, x) ∈ Icc 0 M := by
    obtain ⟨h₀, hU, _⟩ := hu.2 s hs x
    refine ⟨h₀, hU.trans ?_⟩
    exact (finiteHeat_le_zero hm (show 0 < s + ε by positivity) x).trans
      (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone hε (le_add_of_nonneg_left hs))
        (Finset.sum_nonneg fun i _ => hm i))
  have hFexp (x : ℝ) : |f x| ≤
      (∑ i, m i * (heatKernel ε 0 * Real.exp (ε / 2 + |z i|))) * Real.exp (-|x|) := by
    rw [abs_of_nonneg (hf₀ x), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (heatKernel_sub_exp_envelope hε (z i) x) (hm i)
  obtain ⟨C, hC, hEnv⟩ := exists_heatFlow_exp_envelope (T := T) hf₂.continuous
    (Finset.sum_nonneg fun i _ => mul_nonneg (hm i)
      (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_nonneg _))) hFexp
  refine ⟨M, C, hC, ?_, ?_⟩
  · apply backwardAbsorptionTest_spec hf₂ hT (fun x => ⟨hf₀ x, hfM x⟩)
      (D := ∑ i, m i * (Real.sqrt 2 / Real.sqrt ε * heatKernel (2 * ε) 0))
      (E := ∑ i, m i * ((3 / ε) * heatKernel ε 0))
      ?_ ?_ hu.1 (fun p hp => hv p.1 hp.1.1 p.2)
      (fun p hp => (hu.2 p.1 hp.1.1 p.2).2.2)
    · intro x
      rw [hDf]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hm i)]
      exact mul_le_mul_of_nonneg_left
        ((abs_deriv_heatKernel_le hε (x - z i)).trans (mul_le_mul_of_nonneg_left
          (heatKernel_le_at_zero (by positivity) (x - z i)) (by positivity))) (hm i)
    · intro x
      rw [hDDf]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hm i)]
      exact mul_le_mul_of_nonneg_left (abs_deriv_deriv_heatKernel_le hε (x - z i)) (hm i)
  · intro s hs x
    have hS : T - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have he := (hu.2 (T - s) hS.1 x).2.2
    exact (he.le.trans (quadraticAbsorptionMap_le_heatFlow f u 0 (T - s) x)).trans
      ((le_abs_self _).trans (by simpa only [sub_zero] using hEnv _ hS x))

end SBM
