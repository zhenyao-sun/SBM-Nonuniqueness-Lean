import SBM.QuadraticAbsorptionPositive
import SBM.HeatFlowMass

open MeasureTheory Set

namespace SBM

private theorem heatFlow_neg (f : ℝ → ℝ) (t x : ℝ) :
    heatFlow (fun y => -f y) t x = -heatFlow f t x := by
  simpa only [neg_one_mul] using heatFlow_const_mul f (-1) t x

private theorem heatDuhamel_neg (g : ℝ × ℝ → ℝ) (a s x : ℝ) :
    heatDuhamel (fun p => -g p) a s x = -heatDuhamel g a s x := by
  simpa only [neg_one_mul] using heatDuhamel_const_mul g (-1) a s x

private theorem heatFlow_sub {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) (t x : ℝ) :
    heatFlow (fun y => f y - g y) t x = heatFlow f t x - heatFlow g t x := by
  simpa only [sub_eq_add_neg, heatFlow_neg] using
    heatFlow_add_bounded hf hg.neg hM (fun y => by rw [abs_neg]; exact hN y) t x

private theorem mildHeat_le_absInitial {f : ℝ → ℝ} (hf : Measurable f)
    {u c : ℝ × ℝ → ℝ} (hu : Measurable u) (hc : Measurable c)
    {a T M B κ : ℝ} (haT : a ≤ T) (hκ : 0 < κ)
    (hM : ∀ y, |f y| ≤ M) (hB : ∀ v ∈ Icc a T, ∀ y, |u (v, y)| ≤ B)
    (hC : ∀ v ∈ Ioo a T, ∀ y, c (v, y) ∈ Icc 0 κ)
    (hEq : ∀ v ∈ Icc a T, ∀ x,
      u (v, x) = heatFlow f (v - a) x + heatDuhamel (fun p => -(c p * u p)) a v x) :
    ∀ s ∈ Icc a T, ∀ x, u (s, x) ≤ heatFlow (fun y => |f y|) (s - a) x := by
  let v : ℝ × ℝ → ℝ := fun p => heatFlow (fun y => |f y|) (p.1 - a) p.2
  let w : ℝ × ℝ → ℝ := fun p => v p - u p
  let g : ℝ × ℝ → ℝ := fun p => c p * u p
  let f₀ : ℝ → ℝ := fun y => |f y| - f y
  have hmeasV : Measurable v := (measurable_heatFlow_pair hf.abs).comp
    ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  have hmeasW : Measurable w := hmeasV.sub hu
  have hmeasG : Measurable g := hc.mul hu
  have hmeasF : Measurable f₀ := hf.abs.sub hf
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, haT⟩ 0)
  have hf₀ (y : ℝ) : 0 ≤ f₀ y := sub_nonneg.mpr (le_abs_self _)
  have hboundF (y : ℝ) : |f₀ y| ≤ 2 * M := by
    dsimp [f₀]
    calc
      _ ≤ |f y| + |f y| := by
        simpa only [sub_eq_add_neg, abs_of_nonneg (abs_nonneg (f y)), abs_neg] using
          abs_add_le |f y| (-f y)
      _ ≤ _ := by linarith [hM y]
  have hboundW (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) : |w (r, y)| ≤ M + B := by
    dsimp only [w]
    calc
      _ ≤ |v (r, y)| + |u (r, y)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v (r, y)) (-u (r, y))
      _ ≤ _ := add_le_add (abs_heatFlow_le hf.abs
        (fun y => by rw [abs_of_nonneg (abs_nonneg _)]; exact hM y) _ _) (hB r hr y)
  have hboundG (r : ℝ) (hr : r ∈ Ioo a T) (y : ℝ) : |g (r, y)| ≤ κ * B := by
    have hcr := hC r hr y
    dsimp only [g]
    rw [abs_mul, abs_of_nonneg hcr.1]
    exact mul_le_mul hcr.2 (hB r ⟨hr.1.le, hr.2.le⟩ y) (abs_nonneg _) hκ.le
  have hEqW (r : ℝ) (hr : r ∈ Icc a T) (y : ℝ) :
      w (r, y) = heatFlow f₀ (r - a) y + heatDuhamel g a r y := by
    dsimp only [w, v, f₀]
    rw [heatFlow_sub hf.abs hf (fun z => by rw [abs_of_nonneg (abs_nonneg _)]; exact hM z) hM,
      hEq r hr, heatDuhamel_neg]
    dsimp only [g]
    ring
  have hsmall : κ * ((1 - Real.exp (κ * (a - T))) / κ) < 1 := by
    calc
      _ = 1 - Real.exp (κ * (a - T)) := by field_simp [hκ.ne']
      _ < _ := by linarith [Real.exp_pos (κ * (a - T))]
  have hw₀ := mildHeat_nonneg_of_dampedKilling hmeasF hf₀ hmeasW hmeasG
    (c := c) haT hκ hκ.le (mul_nonneg hκ.le hB₀) hsmall hboundF hboundW hboundG hEqW
    (fun r hr y => ⟨sub_nonneg.mpr (hC r hr y).2, sub_le_self _ (hC r hr y).1⟩)
    (fun r hr y => by
      have hnon := mul_nonneg (hC r hr y).1 (heatFlow_nonneg_of_nonneg
        (fun z => abs_nonneg (f z)) (r - a) y)
      dsimp only [w, v, g]
      nlinarith [hnon])
  exact fun s hs x => sub_nonneg.mp (hw₀ s hs x)

/-- The solution of a bounded mild linear equation with nonnegative killing
is dominated in absolute value by the free evolution of the initial absolute
value. The proof uses deterministic exponential damping. -/
theorem abs_mildHeat_killing_le_heatFlow {f : ℝ → ℝ} (hf : Measurable f)
    {u c : ℝ × ℝ → ℝ} (hu : Measurable u) (hc : Measurable c)
    {a T M B κ : ℝ} (haT : a ≤ T) (hκ : 0 < κ)
    (hM : ∀ y, |f y| ≤ M) (hB : ∀ v ∈ Icc a T, ∀ y, |u (v, y)| ≤ B)
    (hC : ∀ v ∈ Ioo a T, ∀ y, c (v, y) ∈ Icc 0 κ)
    (hEq : ∀ v ∈ Icc a T, ∀ x,
      u (v, x) = heatFlow f (v - a) x + heatDuhamel (fun p => -(c p * u p)) a v x) :
    ∀ s ∈ Icc a T, ∀ x, |u (s, x)| ≤ heatFlow (fun y => |f y|) (s - a) x := by
  have h₁ := mildHeat_le_absInitial hf hu hc haT hκ hM hB hC hEq
  have hEqNeg (v : ℝ) (hv : v ∈ Icc a T) (x : ℝ) :
      -u (v, x) = heatFlow (fun y => -f y) (v - a) x +
        heatDuhamel (fun p => -(c p * -u p)) a v x := by
    have he : (fun p => -(c p * -u p)) = fun p => -(-(c p * u p)) := by
      funext p
      ring
    rw [hEq v hv, heatFlow_neg, he, heatDuhamel_neg (fun p => -(c p * u p)), neg_add]
  have h₂ := mildHeat_le_absInitial hf.neg hu.neg hc haT hκ
    (fun y => by rw [abs_neg]; exact hM y)
    (fun v hv y => by rw [abs_neg]; exact hB v hv y) hC hEqNeg
  intro s hs x
  exact abs_le.mpr ⟨by simpa only [abs_neg, neg_neg] using neg_le_neg (h₂ s hs x), h₁ s hs x⟩

/-- The linear killed mild evolution contracts the `L¹` norm of its
integrable initial datum. -/
theorem integral_abs_mildHeat_killing_le {f : ℝ → ℝ} (hf : Measurable f) (hf₁ : Integrable f)
    {u c : ℝ × ℝ → ℝ} (hu : Measurable u) (hc : Measurable c)
    {a T M B κ : ℝ} (haT : a ≤ T) (hκ : 0 < κ)
    (hM : ∀ y, |f y| ≤ M) (hB : ∀ v ∈ Icc a T, ∀ y, |u (v, y)| ≤ B)
    (hC : ∀ v ∈ Ioo a T, ∀ y, c (v, y) ∈ Icc 0 κ)
    (hEq : ∀ v ∈ Icc a T, ∀ x,
      u (v, x) = heatFlow f (v - a) x + heatDuhamel (fun p => -(c p * u p)) a v x)
    {s : ℝ} (hs : s ∈ Icc a T) :
    Integrable (fun x => u (s, x)) ∧ (∫ x, |u (s, x)|) ≤ ∫ x, |f x| := by
  have hpoint := abs_mildHeat_killing_le_heatFlow hf hu hc haT hκ hM hB hC hEq s hs
  have hmajorant := integrable_heatFlow_L1 hf₁.abs (s - a)
  have hint : Integrable (fun x => u (s, x)) := hmajorant.mono'
    (hu.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hpoint x)
  refine ⟨hint, (integral_mono hint.abs hmajorant hpoint).trans_eq ?_⟩
  exact integral_heatFlow_eq hf₁.abs _

/-- Two bounded nonnegative quadratic mild solutions are pointwise dominated
in difference by the free evolution of the initial absolute difference.
Their difference solves the linear equation with killing `(u + v) / 2`. -/
theorem abs_quadraticAbsorption_sub_le_heatFlow {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {u v : ℝ × ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v) {a T M R : ℝ} (haT : a ≤ T) (hR : 0 < R)
    (hMf : ∀ y, |f y| ≤ M) (hMg : ∀ y, |g y| ≤ M)
    (hBu : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p ∈ Icc 0 R)
    (hBv : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), v p ∈ Icc 0 R)
    (hU : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u a p.1 p.2)
    (hV : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), v p = quadraticAbsorptionMap g v a p.1 p.2) :
    ∀ s ∈ Icc a T, ∀ x, |u (s, x) - v (s, x)| ≤
      heatFlow (fun y => |f y - g y|) (s - a) x := by
  let d : ℝ × ℝ → ℝ := fun p => u p - v p
  let c : ℝ × ℝ → ℝ := fun p => (u p + v p) / 2
  have hd : Measurable d := hu.sub hv
  have hc : Measurable c := (hu.add hv).div_const _
  have hBd (r : ℝ) (hr : r ∈ Icc a T) (x : ℝ) : |d (r, x)| ≤ 2 * R := by
    have h₁ := hBu (r, x) ⟨hr, mem_univ _⟩
    have h₂ := hBv (r, x) ⟨hr, mem_univ _⟩
    rw [abs_le]
    constructor <;> dsimp only [d] <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hBc (r : ℝ) (hr : r ∈ Ioo a T) (x : ℝ) : c (r, x) ∈ Icc 0 R := by
    have h₁ := hBu (r, x) ⟨⟨hr.1.le, hr.2.le⟩, mem_univ _⟩
    have h₂ := hBv (r, x) ⟨⟨hr.1.le, hr.2.le⟩, mem_univ _⟩
    constructor <;> dsimp only [c] <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hMd (y : ℝ) : |f y - g y| ≤ 2 * M := by
    have h := abs_add_le (f y) (-g y)
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (by linarith [hMf y, hMg y])
  have hEq (s : ℝ) (hs : s ∈ Icc a T) (x : ℝ) :
      d (s, x) = heatFlow (fun y => f y - g y) (s - a) x +
        heatDuhamel (fun p => -(c p * d p)) a s x := by
    have hUsq (r : ℝ) (hr : r ∈ Ioo a s) (y : ℝ) : |u (r, y) ^ 2| ≤ R ^ 2 := by
      have h := hBu (r, y) ⟨⟨hr.1.le, hr.2.le.trans hs.2⟩, mem_univ _⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h.1 h.2 2
    have hVsq (r : ℝ) (hr : r ∈ Ioo a s) (y : ℝ) : |v (r, y) ^ 2| ≤ R ^ 2 := by
      have h := hBv (r, y) ⟨⟨hr.1.le, hr.2.le.trans hs.2⟩, mem_univ _⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h.1 h.2 2
    have he : (fun p => -(c p * d p)) = fun p => -(1 / 2 : ℝ) * (u p ^ 2 - v p ^ 2) := by
      funext p
      dsimp [c, d]
      ring
    dsimp only [d]
    rw [hU (s, x) ⟨hs, mem_univ _⟩, hV (s, x) ⟨hs, mem_univ _⟩, he,
      heatFlow_sub hf hg hMf hMg, heatDuhamel_const_mul,
      heatDuhamel_sub_bounded (hu.pow_const 2) (hv.pow_const 2) hUsq hVsq]
    unfold quadraticAbsorptionMap
    ring
  exact abs_mildHeat_killing_le_heatFlow (hf.sub hg) hd hc haT hR hMd hBd hBc hEq

/-- The quadratic absorption flow contracts the `L¹` distance of bounded
nonnegative mild solutions with integrable initial difference. -/
theorem quadraticAbsorption_l1_contraction {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hL1 : Integrable (fun y => f y - g y))
    {u v : ℝ × ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    {a T M R : ℝ} (haT : a ≤ T) (hR : 0 < R)
    (hMf : ∀ y, |f y| ≤ M) (hMg : ∀ y, |g y| ≤ M)
    (hBu : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p ∈ Icc 0 R)
    (hBv : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), v p ∈ Icc 0 R)
    (hU : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u a p.1 p.2)
    (hV : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), v p = quadraticAbsorptionMap g v a p.1 p.2)
    {s : ℝ} (hs : s ∈ Icc a T) :
    Integrable (fun x => u (s, x) - v (s, x)) ∧
      (∫ x, |u (s, x) - v (s, x)|) ≤ ∫ x, |f x - g x| := by
  have hp := abs_quadraticAbsorption_sub_le_heatFlow hf hg hu hv haT hR hMf hMg hBu hBv hU hV s hs
  have hdom := integrable_heatFlow_L1 hL1.abs (s - a)
  have hmeas : Measurable (fun x : ℝ => u (s, x) - v (s, x)) :=
    (hu.sub hv).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun x => u (s, x) - v (s, x)) := hdom.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hp x)
  exact ⟨hint, (integral_mono hint.abs hdom hp).trans_eq (integral_heatFlow_eq hL1.abs _)⟩

end SBM
