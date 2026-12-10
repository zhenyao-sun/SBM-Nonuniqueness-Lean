import SBM.InfinitePointSourceRestart

open MeasureTheory Filter Set
open scoped Topology

namespace SBM

/-- Heat flow written as an average of translations of the initial data. -/
theorem heatFlow_eq_integral_shift (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatFlow f t x = ∫ z, heatKernel t z * f (z + x) := by
  rw [heatFlow, if_pos ht]
  let g : ℝ → ℝ := fun y => heatKernel t (x - y) * f y
  rw [← integral_add_right_eq_self g x]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only [g]
    rw [show x - (z + x) = -z by ring, heatKernel_neg]

private theorem hasDerivAt_heatFlow_transfer {f f' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hd : ∀ y, HasDerivAt f (f' y) y)
    {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |f' y| ≤ N)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatFlow f t) (heatFlow f' t x) x := by
  rw [show heatFlow f t = (fun y => ∫ z, heatKernel t z * f (z + y)) from
    funext (heatFlow_eq_integral_shift f ht), heatFlow_eq_integral_shift f' ht]
  have hk := continuous_heatKernel ht
  have hk_int : Integrable (heatKernel t) := by
    simpa only [zero_sub, heatKernel_neg] using integrable_heatKernel_sub ht 0
  have hi (y : ℝ) : Integrable (fun z => heatKernel t z * f (z + y)) := by
    have hm : Continuous (fun z : ℝ => heatKernel t z * f (z + y)) :=
      hk.mul (hf.comp (show Continuous (fun z : ℝ => z + y) by fun_prop))
    refine (hk_int.mul_const M).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (heatKernel_nonneg _ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y z => heatKernel t z * f (z + y))
    (F' := fun y z => heatKernel t z * f' (z + y))
    (bound := fun z => heatKernel t z * N)
    (show (0 : ℝ) < 1 by norm_num)
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi x)
    (hk.mul (hf'.comp (show Continuous (fun z : ℝ => z + x) by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun z y _ => ?_) (hk_int.mul_const N)
    (ae_of_all _ fun z y _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hN _) (heatKernel_nonneg _ _)
  · have h := (hd (z + y)).comp y ((hasDerivAt_id y).const_add z)
    simpa only [id_eq, mul_one] using h.const_mul (heatKernel t z)

private theorem hasDerivAt_heatDuhamel_transfer {g g' : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg' : Measurable g') {a s M N : ℝ}
    (hM : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ M)
    (hN : ∀ v ∈ Ioo a s, ∀ y, |g' (v, y)| ≤ N)
    (hc : ∀ v ∈ Ioo a s, Continuous (fun y => g (v, y)))
    (hc' : ∀ v ∈ Ioo a s, Continuous (fun y => g' (v, y)))
    (hd : ∀ v ∈ Ioo a s, ∀ y, HasDerivAt (fun z => g (v, z)) (g' (v, y)) y)
    (x : ℝ) : HasDerivAt (heatDuhamel g a s) (heatDuhamel g' a s x) x := by
  have hmeas {G : ℝ × ℝ → ℝ} (hG : Measurable G) (z : ℝ) :
      Measurable (fun v => heatFlow (fun y => G (v, y)) (s - v) z) :=
    (measurable_heatFlow_source_varying hG s).comp (measurable_const.prodMk measurable_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z v => heatFlow (fun y => g (v, y)) (s - v) z)
    (F' := fun z v => heatFlow (fun y => g' (v, y)) (s - v) z)
    (μ := (volume : Measure ℝ).restrict (Ioo a s)) (bound := fun _ => N)
    (show (0 : ℝ) < 1 by norm_num)
    (Eventually.of_forall fun z => (hmeas hg z).aestronglyMeasurable)
    (integrableOn_heatFlow_source hg hM x) (hmeas hg' x).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun v hv z _ => by
      simpa only [Real.norm_eq_abs] using abs_heatFlow_le (hc' v hv).measurable (hN v hv) _ z)
    (integrableOn_const (by simp [Real.volume_Ioo]))
    ((ae_restrict_mem measurableSet_Ioo).mono fun v hv z _ =>
      hasDerivAt_heatFlow_transfer (hc v hv) (hc' v hv) (hd v hv) (hM v hv) (hN v hv)
        (sub_pos.mpr hv.2) z)).2

private theorem abs_infinitePointSource_le {F : ℝ → ℝ} {B a v : ℝ}
    (hB : ∀ x, |F x| ≤ B) (ha : 0 < a) (hav : a ≤ v) (x : ℝ) :
    |infinitePointSource F (v, x)| ≤ B / a := by
  have hv := ha.trans_le hav
  rw [infinitePointSource, abs_div, abs_of_pos hv]
  exact (div_le_div_of_nonneg_right (hB _) hv.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg (F 0)).trans (hB 0)) ha hav)

private theorem hasDerivAt_infinitePointSource_space {F : ℝ → ℝ}
    (hF : Differentiable ℝ F) (v x : ℝ) :
    HasDerivAt (fun y => infinitePointSource F (v, y))
      (deriv F (x / Real.sqrt v) / Real.sqrt v / v) x := by
  have h := (hF (x / Real.sqrt v)).hasDerivAt.comp x
    ((hasDerivAt_id x).div_const (Real.sqrt v))
  simpa only [infinitePointSource, Function.comp_apply, id_eq, one_div, div_eq_mul_inv, one_mul] using h.div_const v

private theorem measurable_infinitePointSource {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (infinitePointSource F) :=
  (hF.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst))).div
    measurable_fst

private theorem profile_derivative_of_mild_representation {F f : ℝ → ℝ}
    {g : ℝ × ℝ → ℝ} {a M N : ℝ} (ha : a < 1)
    (hf : Measurable f) (hg : Measurable g)
    (hM : ∀ x, |f x| ≤ M) (hN : ∀ v ∈ Icc a 1, ∀ y, |g (v, y)| ≤ N)
    (he : ∀ x, F x = heatFlow f (1 - a) x + heatDuhamel g a 1 x) :
    Differentiable ℝ F ∧ Continuous (deriv F) ∧ ∃ D ≥ (0 : ℝ), ∀ x, |deriv F x| ≤ D := by
  let gS : ↥(Icc a 1 ×ˢ (univ : Set ℝ)) → ℝ := fun p => g p
  have hw := firstHeatDerivative ha (le_rfl : (1 : ℝ) ≤ 1)
    hf hM (g := gS) (hg.comp measurable_subtype_coe) (fun p => hN p.1.1 p.2.1 p.1.2)
  let w : ℝ → ℝ := fun x => heatFlow f (1 - a) x + heatDuhamel (extendSlabSource gS) a 1 x
  have he' : w = F := by
    funext x
    rw [he]
    change heatFlow f (1 - a) x + heatDuhamel (extendSlabSource gS) a 1 x = _
    congr 1
    unfold heatDuhamel
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    congr 1
    funext y
    exact extendSlabSource_apply gS ⟨(v, y), ⟨⟨hv.1.le, hv.2.le⟩, mem_univ y⟩⟩
  let D := (M * Real.sqrt 2) * (Real.sqrt (1 - a))⁻¹ +
    2 * N * Real.sqrt 2 * Real.sqrt (1 - a)
  have hb (x : ℝ) : DifferentiableAt ℝ w x ∧ |deriv w x| ≤ D := by
    have h := hw.2.2 (1, x) ⟨⟨le_rfl, le_rfl⟩, mem_univ x⟩
    let k := heatFlowSpatialDerivative f (1 - a) x +
      heatDuhamelSpatialDerivative (extendSlabSource gS) a 1 x
    have hd : HasDerivAt w k x := h.1
    exact ⟨hd.differentiableAt, hd.deriv.symm ▸ h.2.2⟩
  have hc : Continuous (deriv w) :=
    hw.2.1.comp_continuous (show Continuous (fun x : ℝ => ((1 : ℝ), x)) by fun_prop)
      (fun x => ⟨⟨le_rfl, le_rfl⟩, mem_univ x⟩)
  rw [← he']
  exact ⟨fun x => (hb x).1, hc, D, (abs_nonneg _).trans (hb 0).2, fun x => (hb x).2⟩

/-- A bounded continuous self-similar profile with the exact restarted
mild identity has a bounded continuous first spatial derivative. -/
theorem infinitePointSource_profile_firstDerivative {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hrestart : ∀ a > 0, ∀ s > a, ∀ x, infinitePointSource F (s, x) =
      quadraticAbsorptionMap (fun z => infinitePointSource F (a, z))
        (infinitePointSource F) a s x) :
    Differentiable ℝ F ∧ Continuous (deriv F) ∧ ∃ D ≥ (0 : ℝ), ∀ x, |deriv F x| ≤ D := by
  let a : ℝ := 1 / 2
  have ha : 0 < a := by norm_num [a]
  have ha₁ : a < 1 := by norm_num [a]
  let u := infinitePointSource F
  have hu : Measurable u := measurable_infinitePointSource hF.measurable
  let f : ℝ → ℝ := fun z => u (a, z)
  let g : ℝ × ℝ → ℝ := fun p => -(1 / 2 : ℝ) * u p ^ 2
  have hg : Measurable g := (hu.pow_const 2).const_mul _
  refine profile_derivative_of_mild_representation ha₁
    (f := f) (g := g) (hu.comp (measurable_const.prodMk measurable_id)) hg
    (abs_infinitePointSource_le hB ha (le_rfl : a ≤ a))
    (N := (1 / 2) * (B / a) ^ 2) (fun v hv y => ?_) (fun x => ?_)
  · change |-(1 / 2 : ℝ) * u (v, y) ^ 2| ≤ _
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg _), ← sq_abs (u (v, y))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_infinitePointSource_le hB ha hv.1 y) _) (by norm_num)
  · have h := hrestart a ha 1 ha₁ x
    change u (1, x) = quadraticAbsorptionMap f u a 1 x at h
    rw [show u (1, x) = F x by simp [u, infinitePointSource], quadraticAbsorptionMap] at h
    rw [h, show heatDuhamel g a 1 x = -(1 / 2 : ℝ) *
      heatDuhamel (fun p => u p ^ 2) a 1 x from heatDuhamel_const_mul _ _ _ _ _]
    ring

/-- The restarted profile is twice continuously differentiable, with a
bounded second derivative. One derivative is transferred to the absorption
source before applying the heat smoothing estimate a second time. -/
theorem infinitePointSource_profile_secondDerivative {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hrestart : ∀ a > 0, ∀ s > a, ∀ x, infinitePointSource F (s, x) =
      quadraticAbsorptionMap (fun z => infinitePointSource F (a, z))
        (infinitePointSource F) a s x) :
    ContDiff ℝ 2 F ∧ ∃ D ≥ (0 : ℝ), ∀ x, |deriv (deriv F) x| ≤ D := by
  obtain ⟨hdF, hcF, D, hD, hbF⟩ := infinitePointSource_profile_firstDerivative hF hB hrestart
  let a : ℝ := 1 / 2
  have ha : 0 < a := by norm_num [a]
  have ha₁ : a < 1 := by norm_num [a]
  let u := infinitePointSource F
  let ux : ℝ × ℝ → ℝ := fun p => infinitePointSource (deriv F) p / Real.sqrt p.1
  have hu : Measurable u := measurable_infinitePointSource hF.measurable
  have hux : Measurable ux :=
    (measurable_infinitePointSource hcF.measurable).div
      (Real.continuous_sqrt.measurable.comp measurable_fst)
  have huc (v : ℝ) : Continuous (fun y => u (v, y)) := by
    change Continuous (fun y => F (y / Real.sqrt v) / v)
    exact (hF.comp (show Continuous (fun y : ℝ => y / Real.sqrt v) by fun_prop)).div_const v
  have huxc (v : ℝ) : Continuous (fun y => ux (v, y)) := by
    change Continuous (fun y => deriv F (y / Real.sqrt v) / v / Real.sqrt v)
    exact ((hcF.comp (show Continuous (fun y : ℝ => y / Real.sqrt v) by fun_prop)).div_const v).div_const _
  have hdu (v y : ℝ) : HasDerivAt (fun z => u (v, z)) (ux (v, y)) y := by
    change HasDerivAt (fun z => infinitePointSource F (v, z))
      (deriv F (y / Real.sqrt v) / v / Real.sqrt v) y
    rw [div_div, mul_comm v, ← div_div]
    exact hasDerivAt_infinitePointSource_space hdF v y
  let M := B / a
  let N := D / a / Real.sqrt a
  have hub (v : ℝ) (hv : a ≤ v) (y : ℝ) : |u (v, y)| ≤ M :=
    abs_infinitePointSource_le hB ha hv y
  have huxb (v : ℝ) (hv : a ≤ v) (y : ℝ) : |ux (v, y)| ≤ N := by
    change |infinitePointSource (deriv F) (v, y) / Real.sqrt v| ≤ N
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (div_le_div_of_nonneg_right (abs_infinitePointSource_le hbF ha hv y)
      (Real.sqrt_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (div_nonneg hD ha.le) (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hv)
  let g : ℝ × ℝ → ℝ := fun p => -(1 / 2 : ℝ) * u p ^ 2
  let gx : ℝ × ℝ → ℝ := fun p => -(u p * ux p)
  have hg : Measurable g := (hu.pow_const 2).const_mul _
  have hgx : Measurable gx := (hu.mul hux).neg
  have hgb (v : ℝ) (hv : a ≤ v) (y : ℝ) : |g (v, y)| ≤ (1 / 2) * M ^ 2 := by
    change |-(1 / 2 : ℝ) * u (v, y) ^ 2| ≤ _
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg _), ← sq_abs (u (v, y))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hub v hv y) _) (by norm_num)
  have hgxb (v : ℝ) (hv : a ≤ v) (y : ℝ) : |gx (v, y)| ≤ M * N := by
    change |-(u (v, y) * ux (v, y))| ≤ _
    rw [abs_neg, abs_mul]
    exact mul_le_mul (hub v hv y) (huxb v hv y) (abs_nonneg _) ((abs_nonneg _).trans (hub v hv y))
  have hdg (v y : ℝ) :
      HasDerivAt (fun z => g (v, z)) (gx (v, y)) y := by
    convert ((hdu v y).pow 2).const_mul (-(1 / 2 : ℝ)) using 1
    dsimp [gx]
    ring
  let w : ℝ → ℝ := fun x => heatFlow (fun y => u (a, y)) (1 - a) x + heatDuhamel g a 1 x
  have hw : w = F := by
    funext x
    have h := hrestart a ha 1 ha₁ x
    change u (1, x) = quadraticAbsorptionMap (fun z => u (a, z)) u a 1 x at h
    rw [show u (1, x) = F x by simp [u, infinitePointSource], quadraticAbsorptionMap] at h
    change heatFlow (fun y => u (a, y)) (1 - a) x + heatDuhamel g a 1 x = F x
    rw [h, show heatDuhamel g a 1 x = -(1 / 2 : ℝ) *
      heatDuhamel (fun p => u p ^ 2) a 1 x from heatDuhamel_const_mul _ _ _ _ _]
    ring
  have he (x : ℝ) : deriv F x =
      heatFlow (fun y => ux (a, y)) (1 - a) x + heatDuhamel gx a 1 x := by
    rw [← hw]
    exact ((hasDerivAt_heatFlow_transfer (huc a) (huxc a) (hdu a)
      (hub a le_rfl) (huxb a le_rfl) (sub_pos.mpr ha₁) x).add
      (hasDerivAt_heatDuhamel_transfer hg hgx
        (fun v hv => hgb v hv.1.le) (fun v hv => hgxb v hv.1.le)
        (fun v _ => continuous_const.mul ((huc v).pow 2))
        (fun v _ => ((huc v).mul (huxc v)).neg)
        (fun v _ => hdg v) x)).deriv
  obtain ⟨hd, hc, E, hE, hb⟩ := profile_derivative_of_mild_representation ha₁ (huxc a).measurable
    hgx (huxb a le_rfl) (fun v hv => hgxb v hv.1) he
  have h₁ : ContDiff ℝ 1 (deriv F) := contDiff_one_iff_deriv.mpr ⟨hd, hc⟩
  exact ⟨contDiff_succ_iff_deriv.mpr ⟨hdF, by norm_num, h₁⟩, E, hE, hb⟩

end SBM
