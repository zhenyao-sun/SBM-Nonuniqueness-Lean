import SBM.PointSourceSpectralProfileRate

open MeasureTheory Set
open scoped NNReal

namespace SBM

/-- The uniform decay of the actual finite profile has a positive power
after choosing the loss strictly below the archived spectral margin. -/
theorem exists_pointSourceProfile_globalSpectralPower {d : ℝ}
    (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      (∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e) ∧
      ∃ hFB : (∀ x, F x ∈ Icc 0 B), ∃ ell : ℝ, ell ∈ Ioo (1 / 2) 1 ∧
        (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
        ∃ β > (0 : ℝ), ∃ M > (0 : ℝ),
          ∀ s ≥ 1, ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit (Real.sqrt s) 0 v → ∀ x,
            F x - v (1, x) ∈ Icc 0 (M * s ^ (-β)) := by
  obtain ⟨B, hB, F, hF, hconv, hFB, ell, hell, hNorm, _⟩ :=
    exists_pointSourceProfile_two_sided_compact_kernel hd hd'
  obtain ⟨C, _, _, F', _, hbar, _, hconv'⟩ :=
    exists_pointSourceProfile_uniform (show 0 < d by linarith) hd'
  have hEq := pointSourceProfile_unique_uniform hconv' hconv
  subst F'
  let e := min (ell - 1 / 2) B / 2
  have he : 0 < e := div_pos (lt_min (sub_pos.mpr hell.1) hB) (by norm_num)
  have heB : e ≤ B := by dsimp [e]; linarith [min_le_right (ell - 1 / 2) B]
  let β := ell - 1 / 2 - e
  have hβ : 0 < β := by
    dsimp [β, e]
    linarith [min_le_left (ell - 1 / 2) B, hell.1]
  obtain ⟨s₀, hs₀, M₀, hM₀, hrate⟩ :=
    pointSourceProfile_timeOne_spectral_rate hF hFB hd hbar hconv hNorm he heB
  let M := M₀ + B * s₀ ^ β
  have hs₀' : 0 < s₀ := zero_lt_one.trans_le hs₀
  have hm : 0 < B * s₀ ^ β := mul_pos hB (Real.rpow_pos_of_pos hs₀' _)
  refine ⟨B, hB, F, hF, hconv, hFB, ell, hell, hNorm, β, hβ, M,
    add_pos_of_nonneg_of_pos hM₀ hm, fun s hs v hv x => ?_⟩
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hnon : 0 ≤ F x - v (1, x) := by
    have hh := finitePointSource_le_infinite hconv (Real.sqrt_nonneg s) hv zero_lt_one x
    exact sub_nonneg.mpr (by simpa [infinitePointSource] using hh)
  refine ⟨hnon, ?_⟩
  by_cases h : s₀ ≤ s
  · have hle := (hrate s h hv x).2
    rw [show (1 / 2 - ell + e) = -β by dsimp [β]; ring] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm.le) (Real.rpow_nonneg hs'.le _))
  · have hp : 1 ≤ s₀ ^ β * s ^ (-β) := by
      rw [Real.rpow_neg hs'.le]
      exact (one_le_div (Real.rpow_pos_of_pos hs' _)).mpr
        (Real.rpow_le_rpow hs'.le (le_of_not_ge h) hβ.le)
    calc
      _ ≤ B := (sub_le_self _ (hv.2.1 1 zero_lt_one x).1).trans (hFB x).2
      _ ≤ B * (s₀ ^ β * s ^ (-β)) :=
        le_mul_of_one_le_right hB.le hp
      _ ≤ M * s ^ (-β) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM₀) (Real.rpow_nonneg hs'.le _)

/-- Uniformly bounded logarithmic weight gap for the actual nonstationary
finite absorption potential, over every physical interval starting at or
after the inverse-square strength time. -/
theorem exists_pointSourceProfile_uniformLogPotential {d : ℝ}
    (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ x, F x ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∃ H > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {a s : ℝ}, (q ^ 2)⁻¹ ≤ a → a ≤ s → ∀ {γ : ℝ → ℝ}, Measurable γ →
          let gap (r : ℝ) := infinitePointSource F (r, γ r) - v (r, γ r)
          IntervalIntegrable gap volume a s ∧ (∫ r in a..s, gap r) ∈ Icc 0 H := by
  obtain ⟨B, hB, F, hF, hconv, hFB, ell, hell, hNorm, β, hβ, M, hM, hRate⟩ :=
    exists_pointSourceProfile_globalSpectralPower hd hd'
  refine ⟨B, hB, F, hF, hFB, ell, hell, hNorm, M / β, by positivity,
    fun q hq v hv a s ha has γ hγ => ?_⟩
  have ha₀ : 0 < a := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le ha
  let Q := q ^ 2
  have hQ : 0 < Q := sq_pos_of_pos hq
  have haQ : 1 ≤ Q * a := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hQ).mp ha
  let gap (r : ℝ) := infinitePointSource F (r, γ r) - v (r, γ r)
  have hgScaled (r : ℝ) (hr : r ∈ Icc a s) (x : ℝ) :
      F (x / Real.sqrt r) - r * v (r, x) ∈ Icc 0 (M * (Q * r) ^ (-β)) := by
    have hr₀ := ha₀.trans_le hr.1
    let b := Real.sqrt r
    have hb : 0 < b := Real.sqrt_pos.mpr hr₀
    obtain ⟨u, hu⟩ := exists_isPointSourceLimit (mul_nonneg hq.le hb.le) 0
    have hscale := hv.parabolic_scale hu hq.le hb zero_lt_one (x / b)
    rw [mul_one, mul_div_cancel₀ _ hb.ne', show b ^ 2 = r from Real.sq_sqrt hr₀.le] at hscale
    have hQb : Real.sqrt (Q * r) = q * b := by
      rw [Real.sqrt_mul hQ.le, show Q = q ^ 2 from rfl, Real.sqrt_sq hq.le]
    change F (x / b) - r * v (r, x) ∈ _
    rw [hscale]
    exact hRate (Q * r) (haQ.trans (mul_le_mul_of_nonneg_left hr.1 hQ.le))
      (show IsPointSourceLimit (Real.sqrt (Q * r)) 0 u by rw [hQb]; exact hu) (x / b)
  have hg (r : ℝ) (hr : r ∈ Icc a s) : gap r ∈ Icc 0 (M * (Q * r) ^ (-β) / r) := by
    have hr₀ := ha₀.trans_le hr.1
    have heq : gap r = (F (γ r / Real.sqrt r) - r * v (r, γ r)) / r := by
      change F (γ r / Real.sqrt r) / r - v (r, γ r) =
        (F (γ r / Real.sqrt r) - r * v (r, γ r)) / r
      field_simp
    rw [heq]
    have h := hgScaled r hr (γ r)
    exact ⟨div_nonneg h.1 hr₀.le, div_le_div_of_nonneg_right h.2 hr₀.le⟩
  have hb (r : ℝ) (hr : r ∈ Icc a s) : (Q * r) ^ (-β) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact haQ.trans (mul_le_mul_of_nonneg_left hr.1 hQ.le)
    · exact neg_nonpos.mpr hβ.le
  have hfinite := integral_pointSourcePathPotential_gap hF.measurable hγ hv.1 ha₀ has
    (e := M) (fun r hr x => ⟨(hgScaled r hr x).1, (hgScaled r hr x).2.trans
      (mul_le_of_le_one_right hM.le (hb r hr))⟩)
  change IntervalIntegrable gap volume a s ∧ _
  refine ⟨hfinite.1, hfinite.2.1, ?_⟩
  let E (r : ℝ) := M * (Q * r) ^ (-β) / r
  have hE : ContinuousOn E (Icc a s) := by
    intro r hr
    have hr₀ := ha₀.trans_le hr.1
    have hQ₀ := mul_pos hQ hr₀
    have hh : ContinuousAt (fun z : ℝ => (Q * z) ^ (-β)) r :=
      (Real.continuousAt_rpow_const (Q * r) (-β) (Or.inl hQ₀.ne')).comp
        (show ContinuousAt (fun z : ℝ => Q * z) r by fun_prop)
    exact ((continuousAt_const.mul hh).div continuousAt_id hr₀.ne').continuousWithinAt
  have hEI : IntervalIntegrable E volume a s := hE.intervalIntegrable_of_Icc has
  have hbound : (∫ r in a..s, gap r) ≤ ∫ r in a..s, E r :=
    intervalIntegral.integral_mono_on has hfinite.1 hEI fun r hr => (hg r hr).2
  let P (r : ℝ) := -(M / β) * (Q * r) ^ (-β)
  have hdP (r : ℝ) (hr : r ∈ uIcc a s) : HasDerivAt P (E r) r := by
    rw [uIcc_of_le has] at hr
    have hr₀ := ha₀.trans_le hr.1
    have hp := mul_pos hQ hr₀
    have hd := ((Real.hasDerivAt_rpow_const (x := Q * r) (p := -β) (Or.inl hp.ne')).comp r
      ((hasDerivAt_id r).const_mul Q)).const_mul (-(M / β))
    convert hd using 1
    try simp only [id_eq, one_mul]
    have heq : (Q * r) ^ (-β - 1) = (Q * r) ^ (-β) / (Q * r) := by
      rw [Real.rpow_sub hp, Real.rpow_one]
    rw [heq]
    dsimp [E]
    field_simp [hβ.ne', hQ.ne', hr₀.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdP hEI] at hbound
  have hPa : -(M / β) ≤ P a := by
    dsimp [P]
    have h := hb a ⟨le_rfl, has⟩
    nlinarith [mul_le_of_le_one_right (div_nonneg hM.le hβ.le) h]
  have hPs : P s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hM.le hβ.le))
      (Real.rpow_nonneg (mul_nonneg hQ.le (ha₀.trans_le has).le) _)
  exact hbound.trans (by linarith)

/-- The ratio of the actual finite and infinite killing weights is bounded
uniformly on all measurable paths after the inverse-square strength time.
Continuous paths are included. -/
theorem exists_pointSourceProfile_uniformPathWeightRatio {d : ℝ}
    (hd : 1 / 4 < d) (hd' : d < 1 / 2) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∃ K > (0 : ℝ),
      ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {a s : ℝ}, (q ^ 2)⁻¹ ≤ a → a ≤ s → ∀ {γ : ℝ → ℝ}, Measurable γ →
          let p (r : ℝ) := v (r, γ r)
          let pInf (r : ℝ) := infinitePointSource F (r, γ r)
          Real.exp (-(∫ r in a..s, p r)) / Real.exp (-(∫ r in a..s, pInf r)) ∈ Icc 1 K := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hNorm, H, hH, hGap⟩ :=
    exists_pointSourceProfile_uniformLogPotential hd hd'
  refine ⟨F, hF, Real.exp H, Real.exp_pos _, fun q hq v hv a s ha has γ hγ => ?_⟩
  have ha₀ : 0 < a := (inv_pos.mpr (sq_pos_of_pos hq)).trans_le ha
  let p (r : ℝ) := v (r, γ r)
  let pInf (r : ℝ) := infinitePointSource F (r, γ r)
  have haB : 0 ≤ B / a := div_nonneg hB.le ha₀.le
  have hp (r : ℝ) (hr : r ∈ Icc a s) : p r ∈ Icc 0 (q * heatKernel a 0) := by
    have hr₀ := ha₀.trans_le hr.1
    obtain ⟨h₀, h₁⟩ := hv.2.1 r hr₀ (γ r)
    refine ⟨h₀, h₁.trans (mul_le_mul_of_nonneg_left ?_ hq.le)⟩
    exact (heatKernel_le_at_zero hr₀ _).trans (heatKernel_zero_antitone ha₀ hr.1)
  have hpInf (r : ℝ) (hr : r ∈ Icc a s) : pInf r ∈ Icc 0 (B / a) := by
    have hr₀ := ha₀.trans_le hr.1
    change F (γ r / Real.sqrt r) / r ∈ Icc 0 (B / a)
    exact ⟨div_nonneg (hFB _).1 hr₀.le,
      (div_le_div_of_nonneg_right (hFB _).2 hr₀.le).trans (div_le_div_of_nonneg_left hB.le ha₀ hr.1)⟩
  have hm : Measurable p := hv.1.comp (measurable_id.prodMk hγ)
  have hmInf : Measurable pInf :=
    (hF.measurable.comp (hγ.div Real.continuous_sqrt.measurable)).div measurable_id
  have hpI : IntervalIntegrable p volume a s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
    refine (integrableOn_const (C := q * heatKernel a 0) (by simp)).mono'
      hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_)
    have h := hp r ⟨hr.1.le, hr.2⟩
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hpInfI : IntervalIntegrable pInf volume a s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
    refine (integrableOn_const (C := B / a) (by simp)).mono'
      hmInf.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_)
    have h := hpInf r ⟨hr.1.le, hr.2⟩
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have h := (hGap q hq hv ha has hγ).2
  change (∫ r in a..s, pInf r - p r) ∈ Icc 0 H at h
  rw [intervalIntegral.integral_sub hpInfI hpI] at h
  change Real.exp (-(∫ r in a..s, p r)) / Real.exp (-(∫ r in a..s, pInf r)) ∈ Icc 1 (Real.exp H)
  rw [← Real.exp_sub, show -(∫ r in a..s, p r) - -(∫ r in a..s, pInf r) =
    (∫ r in a..s, pInf r) - ∫ r in a..s, p r by ring]
  exact ⟨Real.one_le_exp_iff.mpr h.1, Real.exp_le_exp.mpr h.2⟩

end SBM
