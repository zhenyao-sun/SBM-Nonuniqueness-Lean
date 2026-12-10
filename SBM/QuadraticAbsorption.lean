import SBM.Duhamel

open MeasureTheory Set

namespace SBM

private theorem integrable_heatKernel_mul_bounded {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y) * f y) := by
  have hc : Continuous (fun y : ℝ => heatKernel t (x - y)) :=
    (continuous_heatKernel ht).comp (continuous_const.sub continuous_id)
  refine ((integrable_heatKernel_sub ht x).mul_const M).mono'
    ((hc.measurable.mul hf).aestronglyMeasurable) ?_
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM y) (heatKernel_nonneg _ _)

private theorem heatFlow_sub_bounded {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) (t x : ℝ) :
    heatFlow (fun y => f y - g y) t x = heatFlow f t x - heatFlow g t x := by
  by_cases ht : 0 < t
  · simp only [heatFlow, if_pos ht, mul_sub]
    exact integral_sub (integrable_heatKernel_mul_bounded hf hM ht x)
      (integrable_heatKernel_mul_bounded hg hN ht x)
  · simp [heatFlow, ht]

/-- Subtraction commutes with the Duhamel integral for bounded measurable sources. -/
theorem heatDuhamel_sub_bounded {g h : ℝ × ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    {a s M N : ℝ} (hM : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ M)
    (hN : ∀ v ∈ Ioo a s, ∀ y, |h (v, y)| ≤ N) (x : ℝ) :
    heatDuhamel (fun p => g p - h p) a s x =
      heatDuhamel g a s x - heatDuhamel h a s x := by
  rw [heatDuhamel, heatDuhamel, heatDuhamel,
    ← integral_sub (integrableOn_heatFlow_source hg hM x) (integrableOn_heatFlow_source hh hN x)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  exact heatFlow_sub_bounded (hg.comp (measurable_const.prodMk measurable_id))
    (hh.comp (measurable_const.prodMk measurable_id)) (hM v hv) (hN v hv) (s - v) x

/-- The Picard map for the mild heat equation with quadratic absorption. -/
noncomputable def quadraticAbsorptionMap (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (a s x : ℝ) : ℝ :=
  heatFlow f (s - a) x - (1 / 2 : ℝ) * heatDuhamel (fun p => u p ^ 2) a s x

theorem measurable_quadraticAbsorptionMap {f : ℝ → ℝ} (hf : Measurable f)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => quadraticAbsorptionMap f u a p.1 p.2) := by
  exact ((measurable_heatFlow_pair hf).comp
    ((measurable_fst.sub measurable_const).prodMk measurable_snd)).sub
    ((measurable_heatDuhamel (hu.pow_const 2) a).const_mul (1 / 2))

private theorem abs_sq_le_of_abs_le {x R : ℝ} (hx : |x| ≤ R) : |x ^ 2| ≤ R ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- The quadratic absorption map takes bounded inputs to the claimed short-time ball. -/
theorem abs_quadraticAbsorptionMap_le {f : ℝ → ℝ} (hf : Measurable f)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) {a s Mf R : ℝ}
    (has : a ≤ s) (hMf : ∀ y, |f y| ≤ Mf)
    (hR : ∀ v ∈ Ioo a s, ∀ y, |u (v, y)| ≤ R) (x : ℝ) :
    |quadraticAbsorptionMap f u a s x| ≤ Mf + R ^ 2 * (s - a) / 2 := by
  have hsquare : ∀ v ∈ Ioo a s, ∀ y, |u (v, y) ^ 2| ≤ R ^ 2 :=
    fun v hv y => abs_sq_le_of_abs_le (hR v hv y)
  have hD := abs_heatDuhamel_le (hu.pow_const 2) has hsquare x
  unfold quadraticAbsorptionMap
  calc
    _ ≤ |heatFlow f (s - a) x| + |(1 / 2 : ℝ) * heatDuhamel (fun p => u p ^ 2) a s x| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (heatFlow f (s - a) x)
        (-((1 / 2 : ℝ) * heatDuhamel (fun p => u p ^ 2) a s x))
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using
        add_le_add (abs_heatFlow_le hf hMf _ _)
          (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 1 / 2))

/-- The short-time Lipschitz estimate for the quadratic absorption map in the
uniform norm. On a slab of length `L` its Lipschitz constant is at most `R * L`. -/
theorem abs_quadraticAbsorptionMap_sub_le (f : ℝ → ℝ) {u v : ℝ × ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v) {a s R D : ℝ} (has : a ≤ s)
    (hRu : ∀ t ∈ Ioo a s, ∀ y, |u (t, y)| ≤ R)
    (hRv : ∀ t ∈ Ioo a s, ∀ y, |v (t, y)| ≤ R)
    (hclose : ∀ t ∈ Ioo a s, ∀ y, |u (t, y) - v (t, y)| ≤ D) (x : ℝ) :
    |quadraticAbsorptionMap f u a s x - quadraticAbsorptionMap f v a s x| ≤ R * (s - a) * D := by
  have hquad : ∀ t ∈ Ioo a s, ∀ y, |u (t, y) ^ 2 - v (t, y) ^ 2| ≤ (2 * R) * D := by
    intro t ht y
    rw [sq_sub_sq, abs_mul]
    have hsum : |u (t, y) + v (t, y)| ≤ 2 * R :=
      (abs_add_le _ _).trans (by linarith [hRu t ht y, hRv t ht y])
    exact mul_le_mul hsum (hclose t ht y) (abs_nonneg _) ((abs_nonneg _).trans hsum)
  have hsub := heatDuhamel_sub_bounded (hu.pow_const 2) (hv.pow_const 2)
    (fun t ht y => abs_sq_le_of_abs_le (hRu t ht y))
    (fun t ht y => abs_sq_le_of_abs_le (hRv t ht y)) x
  have h := abs_heatDuhamel_le ((hu.pow_const 2).sub (hv.pow_const 2)) has hquad x
  unfold quadraticAbsorptionMap
  rw [show ∀ z U V : ℝ, z - (1 / 2 : ℝ) * U - (z - (1 / 2 : ℝ) * V) =
      -(1 / 2 : ℝ) * (U - V) by intros; ring, ← hsub, abs_mul]
  have hh : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hh]
  calc
    _ ≤ (1 / 2 : ℝ) * ((2 * R) * D * (s - a)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- The mild quadratic map is bounded above by the homogeneous free heat flow. -/
theorem quadraticAbsorptionMap_le_heatFlow (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (a s x : ℝ) : quadraticAbsorptionMap f u a s x ≤ heatFlow f (s - a) x := by
  unfold quadraticAbsorptionMap
  apply sub_le_self
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro v
  unfold heatFlow
  dsimp only
  split
  · exact integral_nonneg (fun y => mul_nonneg (heatKernel_nonneg _ _) (sq_nonneg _))
  · exact sq_nonneg _

/-- Bounded measurable fixed points of the mild quadratic map on a short
slab are unique within the radius used for the contraction. -/
theorem quadraticAbsorptionMap_fixedPoint_unique (f : ℝ → ℝ) {u v : ℝ × ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v) {a T R : ℝ} (haT : a ≤ T) (hR : 0 ≤ R)
    (hshort : R * (T - a) < 1)
    (hRu : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), |u p| ≤ R)
    (hRv : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), |v p| ≤ R)
    (hU : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u a p.1 p.2)
    (hV : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), v p = quadraticAbsorptionMap f v a p.1 p.2) :
    EqOn u v (Icc a T ×ˢ (univ : Set ℝ)) := by
  let S := Icc a T ×ˢ (univ : Set ℝ)
  let A : Set ℝ := range (fun p : S => |u p - v p|)
  let D := sSup A
  let p₀ : S := ⟨(a, 0), ⟨le_rfl, haT⟩, mem_univ 0⟩
  have hne : A.Nonempty := ⟨_, mem_range_self p₀⟩
  have hub : BddAbove A := by
    refine ⟨2 * R, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hdiff : |u p - v p| ≤ |u p| + |v p| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (u p) (-v p)
    exact hdiff.trans (by linarith [hRu p p.property, hRv p p.property])
  have hmax (p : ℝ × ℝ) (hp : p ∈ S) : |u p - v p| ≤ D :=
    le_csSup hub ⟨⟨p, hp⟩, rfl⟩
  have hD : 0 ≤ D := (abs_nonneg _).trans (hmax p₀ p₀.property)
  have hcontr : D ≤ (R * (T - a)) * D := by
    apply csSup_le hne
    rintro _ ⟨p, rfl⟩
    have hsub (t : ℝ) (ht : t ∈ Ioo a p.val.1) (y : ℝ) : (t, y) ∈ S :=
      ⟨⟨ht.1.le, ht.2.le.trans p.property.1.2⟩, mem_univ y⟩
    calc
      _ = |quadraticAbsorptionMap f u a p.val.1 p.val.2 -
          quadraticAbsorptionMap f v a p.val.1 p.val.2| := by
        rw [← hU p p.property, ← hV p p.property]
      _ ≤ R * (p.val.1 - a) * D :=
        abs_quadraticAbsorptionMap_sub_le f hu hv p.property.1.1
          (fun t ht y => hRu _ (hsub t ht y))
          (fun t ht y => hRv _ (hsub t ht y))
          (fun t ht y => hmax _ (hsub t ht y)) _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right p.property.1.2 a) hR) hD
  have hz : D = 0 := by
    rcases hD.eq_or_lt with h | h
    · exact h.symm
    · exact False.elim ((not_lt_of_ge hcontr) (by simpa using mul_lt_mul_of_pos_right hshort h))
  intro p hp
  have habs : |u p - v p| ≤ 0 := (hmax p hp).trans_eq hz
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))

end SBM
