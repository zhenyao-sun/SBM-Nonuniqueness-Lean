import SBM.RegularizedCriticalWeightedDrift

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

/-- The actual ordered-pair noise and drift rates have a common bound
by the upper field's mass. The mixed coefficient is retained exactly. -/
theorem critical_weighted_pair_rate_bounds
    {η M B θ : ℝ} (hη : 0 ≤ η)
    {u v G ψ : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hG : Measurable G) (hψ : Measurable ψ) (hui : Integrable u) (hvi : Integrable v)
    (h₀ : ∀ x, 0 ≤ v x) (hOrd : ∀ x, v x ≤ u x)
    (hGB : ∀ x, |G x| ≤ M) (hψB : ∀ x, |ψ x| ≤ B) :
    let g (x : ℝ) := G x * regularizedCoeff η (v x)
    let k (x : ℝ) := ψ x * (regularizedCoeff η (u x) - regularizedCoeff η (v x))
    let b := ∫ x, (1 / 2 : ℝ) * G x ^ 2 * v x
    let D := (∫ x, g x * g x) + 2 * θ * (∫ x, g x * k x) + θ ^ 2 * (∫ x, k x * k x)
    |b| ≤ (2 * (M ^ 2 + θ ^ 2 * B ^ 2)) * (∫ x, u x) ∧
      D ∈ Icc 0 ((2 * (M ^ 2 + θ ^ 2 * B ^ 2)) * (∫ x, u x)) := by
  intro g k b D
  have hu₀ (x : ℝ) := (h₀ x).trans (hOrd x)
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have hgm : Measurable g := hG.mul (hσ.comp hv)
  have hkm : Measurable k := hψ.mul ((hσ.comp hu).sub (hσ.comp hv))
  have hGSq (x : ℝ) : G x ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hGB x) 2
  have hPSq (x : ℝ) : ψ x ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hψB x) 2
  have hgs (x : ℝ) : g x ^ 2 ≤ M ^ 2 * v x := by
    unfold g
    rw [mul_pow]
    exact mul_le_mul (hGSq x) (regularizedCoeff_sq_le hη (h₀ x)) (sq_nonneg _) (sq_nonneg _)
  have hks (x : ℝ) : k x ^ 2 ≤ B ^ 2 * (u x - v x) := by
    unfold k
    rw [mul_pow]
    exact mul_le_mul (hPSq x)
      (by simpa only [abs_of_nonneg (sub_nonneg.mpr (hOrd x))] using
        regularizedCoeff_sq_sub_le hη (hu₀ x) (h₀ x)) (sq_nonneg _) (sq_nonneg _)
  have hgi : Integrable (fun x => g x ^ 2) :=
    (hvi.const_mul _).mono' (hgm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hgs x))
  have hki : Integrable (fun x => k x ^ 2) :=
    ((hui.sub hvi).const_mul _).mono' (hkm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hks x))
  have hgmLp : MemLp g 2 volume := (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr hgi
  have hkmLp : MemLp k 2 volume := (memLp_two_iff_integrable_sq hkm.aestronglyMeasurable).mpr hki
  have hgki : Integrable (fun x => g x * k x) volume := hgmLp.integrable_mul hkmLp
  let E := 2 * (M ^ 2 + θ ^ 2 * B ^ 2)
  have hU (x : ℝ) : (g x + θ * k x) ^ 2 ≤ E * u x := by
    have hg := (hgs x).trans (mul_le_mul_of_nonneg_left (hOrd x) (sq_nonneg M))
    have hk := (hks x).trans
      (mul_le_mul_of_nonneg_left (sub_le_self (u x) (h₀ x)) (sq_nonneg B))
    have hks := mul_le_mul_of_nonneg_left hk (sq_nonneg θ)
    unfold E
    nlinarith only [hg, hks, sq_nonneg (g x - θ * k x)]
  have hi : Integrable (fun x => (g x + θ * k x) ^ 2) :=
    (hui.const_mul E).mono' ((hgm.add (hkm.const_mul θ)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hU x))
  have hPoly : D = ∫ x, (g x + θ * k x) ^ 2 := by
    have hEq : (fun x => (g x + θ * k x) ^ 2) = fun x =>
        g x ^ 2 + (2 * θ) * (g x * k x) + θ ^ 2 * k x ^ 2 := by
      funext x
      ring
    have hAdd := integral_add (hgi.add (hgki.const_mul (2 * θ))) (hki.const_mul (θ ^ 2))
    simp only [Pi.add_apply] at hAdd
    rw [hEq, hAdd, integral_add hgi (hgki.const_mul (2 * θ)), integral_const_mul, integral_const_mul]
    simp only [D, pow_two]
  have hβ (x : ℝ) : (1 / 2 : ℝ) * G x ^ 2 * v x ≤ E * u x := by
    have h₁ := mul_le_mul (hGSq x) (hOrd x) (h₀ x) (sq_nonneg M)
    unfold E
    nlinarith only [h₁, mul_nonneg (sq_nonneg M) (hu₀ x),
      mul_nonneg (mul_nonneg (sq_nonneg θ) (sq_nonneg B)) (hu₀ x)]
  have hbi : Integrable (fun x => (1 / 2 : ℝ) * G x ^ 2 * v x) :=
    (hui.const_mul E).mono' (((hG.pow_const 2).const_mul (1 / 2 : ℝ)).mul hv).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (by positivity) (h₀ x))).trans_le (hβ x))
  constructor
  · have hEn : 0 ≤ b := integral_nonneg fun x => mul_nonneg (by positivity) (h₀ x)
    rw [abs_of_nonneg hEn, ← integral_const_mul E]
    exact integral_mono hbi (hui.const_mul E) hβ
  · rw [hPoly, ← integral_const_mul E]
    exact ⟨integral_nonneg fun _ => sq_nonneg _, integral_mono hi (hui.const_mul E) hU⟩

/-- The self-bracket drift of the lower absorption pairing is
exactly the square-root regularization error. -/
theorem critical_weighted_self_drift_eq {η M : ℝ} (hη : 0 ≤ η)
    {v G : ℝ → ℝ} (hv : Measurable v) (hG : Measurable G)
    (hvi : Integrable v) (hGI : Integrable G)
    (hv₀ : ∀ x, 0 ≤ v x) (hG₀ : ∀ x, 0 ≤ G x) (hGB : ∀ x, G x ≤ M) :
    (∫ x, (G x * regularizedCoeff η (v x)) ^ 2) / 2 -
        (∫ x, (1 / 2 : ℝ) * G x ^ 2 * v x) =
      -Real.sqrt η * ∫ x, regularizedCoeff η (v x) * G x ^ 2 := by
  have hM : 0 ≤ M := (hG₀ 0).trans (hGB 0)
  have hσ : Measurable (regularizedCoeff η) :=
    (Real.continuous_sqrt.measurable.comp ((measurable_id.max measurable_const).add_const η)).sub_const _
  have hGSq (x : ℝ) : G x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hG₀ x) (hGB x) 2
  have hvi' : Integrable (fun x => G x ^ 2 * v x) :=
    (hvi.const_mul (M ^ 2)).mono' ((hG.pow_const 2).mul hv).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hv₀ x))]
        exact mul_le_mul_of_nonneg_right (hGSq x) (hv₀ x))
  have hGi' : Integrable (fun x => regularizedCoeff η (v x) * G x ^ 2) := by
    have hσb (x : ℝ) : regularizedCoeff η (v x) ≤ v x + 1 := by
      have hσ₀ := regularizedCoeff_nonneg η (v x)
      have hs := regularizedCoeff_sq_le hη (hv₀ x)
      nlinarith only [hs, sq_nonneg (regularizedCoeff η (v x) - 1 / 2)]
    have hBound (x : ℝ) : regularizedCoeff η (v x) * G x ^ 2 ≤ M ^ 2 * v x + M * G x := by
      have hG' : G x ^ 2 ≤ M * G x := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hGB x) (hG₀ x)
      calc
        _ ≤ (v x + 1) * G x ^ 2 := mul_le_mul_of_nonneg_right (hσb x) (sq_nonneg _)
        _ = G x ^ 2 * v x + G x ^ 2 := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hGSq x) (hv₀ x)) hG'
    exact ((hvi.const_mul _).add (hGI.const_mul _)).mono'
      ((hσ.comp hv).mul (hG.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (regularizedCoeff_nonneg _ _) (sq_nonneg _))).trans_le (hBound x))
  have he (x : ℝ) : (G x * regularizedCoeff η (v x)) ^ 2 =
      G x ^ 2 * v x - (2 * Real.sqrt η) * (regularizedCoeff η (v x) * G x ^ 2) := by
    rw [mul_pow, regularizedCoeff_sq hη (hv₀ x)]
    ring
  simp_rw [he]
  have hInt := integral_sub hvi' (hGi'.const_mul (2 * Real.sqrt η))
  rw [hInt, integral_const_mul, show (∫ x, (1 / 2 : ℝ) * G x ^ 2 * v x) =
    (1 / 2 : ℝ) * (∫ x, G x ^ 2 * v x) from by simp_rw [mul_assoc, integral_const_mul]]
  ring

/-- The weighted exponential drift of the actual ordered spatial
fields is nonpositive and has the archived quantitative lower bound. -/
theorem critical_weighted_drift_bounds_of_mass
    {η q A m : ℝ} (hη : 0 ≤ η) (hq : 0 ≤ q)
    {u v G ψ : ℝ → ℝ} (hv : Measurable v) (hG : Measurable G)
    (hvi : Integrable v) (hGI : Integrable G) (hGv : Integrable (fun x => v x * G x))
    (h₀ : ∀ x, 0 ≤ v x) (hOrd : ∀ x, v x ≤ u x)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hG₀ : ∀ x, 0 ≤ G x)
    (hGq : ∀ x, G x ≤ q) (hGA : ∀ x, G x ≤ A)
    (hGmass : (∫ x, G x) ≤ m)
    (hY : Integrable (fun x => ψ x * (u x - v x)))
    (hMixed : Integrable (fun x => ψ x * G x * regularizedCoeff η (v x) *
      (regularizedCoeff η (u x) - regularizedCoeff η (v x)))) :
    let X := ∫ x, v x * G x
    let Y := ∫ x, ψ x * (u x - v x)
    let D := (∫ x, (G x * regularizedCoeff η (v x)) ^ 2) / 2 -
      (∫ x, (1 / 2 : ℝ) * G x ^ 2 * v x)
    let C := ∫ x, ψ x * G x * regularizedCoeff η (v x) *
      (regularizedCoeff η (u x) - regularizedCoeff η (v x))
    ((-(A / 2) * (Real.exp (-X) * Y) -
        (Real.sqrt η * (q * Real.sqrt m)) * Y ≤
      Real.exp (-X) * (Y * D - C)) ∧ Real.exp (-X) * (Y * D - C) ≤ 0) := by
  intro X Y D C
  have hY₀ : 0 ≤ Y := integral_nonneg fun x => mul_nonneg (hψ₀ x) (sub_nonneg.mpr (hOrd x))
  have hD : D = -Real.sqrt η * ∫ x, regularizedCoeff η (v x) * G x ^ 2 :=
    critical_weighted_self_drift_eq hη hv hG hvi hGI h₀ hG₀ hGq
  have hCUp : C ≤ A / 2 * Y :=
    critical_weighted_mixed_bracket_le hη h₀ hOrd hψ₀
      (fun x => ⟨hG₀ x, hGA x⟩) hY hMixed
  have hC₀ : 0 ≤ C := by
    apply integral_nonneg
    intro x
    have hs : regularizedCoeff η (v x) ≤ regularizedCoeff η (u x) := by
      unfold regularizedCoeff
      exact sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add_right (max_le_max (hOrd x) le_rfl) η)) _
    exact mul_nonneg (mul_nonneg (mul_nonneg (hψ₀ x) (hG₀ x))
      (regularizedCoeff_nonneg _ _)) (sub_nonneg.mpr hs)
  have hSelf := critical_weighted_self_bracket_error_of_mass hη hq hY₀ hG hv hG₀ h₀ hGq hGI hGmass hGv
  have hSelf' : Real.sqrt η * (Real.exp (-X) * Y) * (∫ x, regularizedCoeff η (v x) * G x ^ 2) ≤
      Real.sqrt η * Y * (q * Real.sqrt m) := hSelf
  have hExp : 0 ≤ Real.exp (-X) := (Real.exp_pos _).le
  constructor
  · rw [hD]
    have hCr := mul_le_mul_of_nonneg_left hCUp hExp
    nlinarith only [hSelf', hCr]
  · have hD₀ : D ≤ 0 := by
      rw [hD]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
        (integral_nonneg fun x => mul_nonneg (regularizedCoeff_nonneg _ _) (sq_nonneg _))
    exact mul_nonpos_of_nonneg_of_nonpos hExp
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hY₀ hD₀).trans hC₀))

/-- The weighted exponential drift of the actual ordered spatial
fields is nonpositive and has the archived quantitative lower bound. -/
theorem critical_weighted_drift_bounds
    {η q A : ℝ} (hη : 0 ≤ η) (hq : 0 ≤ q)
    {u v G ψ : ℝ → ℝ} (hv : Measurable v) (hG : Measurable G)
    (hvi : Integrable v) (hGI : Integrable G) (hGv : Integrable (fun x => v x * G x))
    (h₀ : ∀ x, 0 ≤ v x) (hOrd : ∀ x, v x ≤ u x)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hG₀ : ∀ x, 0 ≤ G x)
    (hGq : ∀ x, G x ≤ q) (hGA : ∀ x, G x ≤ A)
    (hGmass : (∫ x, G x) ≤ 2 * q)
    (hY : Integrable (fun x => ψ x * (u x - v x)))
    (hMixed : Integrable (fun x => ψ x * G x * regularizedCoeff η (v x) *
      (regularizedCoeff η (u x) - regularizedCoeff η (v x)))) :
    let X := ∫ x, v x * G x
    let Y := ∫ x, ψ x * (u x - v x)
    let D := (∫ x, (G x * regularizedCoeff η (v x)) ^ 2) / 2 -
      (∫ x, (1 / 2 : ℝ) * G x ^ 2 * v x)
    let C := ∫ x, ψ x * G x * regularizedCoeff η (v x) *
      (regularizedCoeff η (u x) - regularizedCoeff η (v x))
    ((-(A / 2) * (Real.exp (-X) * Y) -
        (Real.sqrt η * (Real.sqrt 2 * (q * Real.sqrt q))) * Y ≤
      Real.exp (-X) * (Y * D - C)) ∧ Real.exp (-X) * (Y * D - C) ≤ 0) := by
  dsimp only
  have h := critical_weighted_drift_bounds_of_mass hη hq hv hG hvi hGI hGv h₀ hOrd
    hψ₀ hG₀ hGq hGA hGmass hY hMixed
  dsimp only at h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa only [mul_left_comm q (Real.sqrt 2)] using h


end SBM
