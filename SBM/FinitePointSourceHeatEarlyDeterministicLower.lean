import SBM.FinitePointSourceHeatFreeDomination
import SBM.PointMassHeatScalarGaussian
import SBM.QuadraticAbsorption

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

private theorem integral_early_invSqrt {s : ℝ} (hs : 0 < s) :
    (∫ r in Ioo 0 s, (Real.sqrt r)⁻¹) = 2 * Real.sqrt s := integral_invSqrt_pos hs.le

/-- The zero-start finite-source kernel preserves at least the exact
exponential of the integrated free heat majorant, proved by deterministic
comparison on restarted slabs and passage to the initial time. -/
theorem finitePointSourceKilledHeatKernel_zero_lower {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (y x : ℝ) :
    Real.exp (-2 * (q / Real.sqrt (2 * Real.pi)) * Real.sqrt s) * heatKernel s (x - y) ≤
      finitePointSourceKilledHeatKernel v 0 s y x := by
  let D := q / Real.sqrt (2 * Real.pi)
  let u (p : ℝ × ℝ) := finitePointSourceKilledHeatKernel v 0 p.1 y p.2
  have hD : 0 ≤ D := by positivity
  have hu : Measurable u := (measurable_finitePointSourceKilledHeatKernel_joint hq le_rfl hv).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hU (r : ℝ) (hr : 0 < r) (z : ℝ) : u (r, z) ∈ Icc 0 (heatKernel r (z - y)) := by
    simpa only [sub_zero] using finitePointSourceKilledHeatKernel_mem_Icc_free hq le_rfl hr hv y z
  let α (r : ℝ) := 1 - 2 * D * Real.sqrt r
  let E (c r : ℝ) := α c * Real.exp (-2 * D * (Real.sqrt r - Real.sqrt c))
  have hnear (c : ℝ) (hc : 0 < c) (z : ℝ) : α c * heatKernel c (z - y) ≤ u (c, z) := by
    let g (p : ℝ × ℝ) := -(v p * u p)
    have hb : IntegrableOn (fun r : ℝ => D * (Real.sqrt r)⁻¹) (Ioo 0 c) :=
      (integrableOn_invSqrt_pos hc.le).const_mul _
    have hd := abs_heatDuhamel_le_pointMassEnvelope (hv.1.mul hu).neg
      (a := 0) (s := c) (y := y) hb (fun r hr x => ?_) z
    · rw [integral_const_mul, integral_early_invSqrt hc, sub_zero] at hd
      have hh := finitePointSourceKilledHeatKernel_zero_time_mild hq hv hc y z
      change u (c, z) = heatKernel c (z - y) + heatDuhamel g 0 c z at hh
      rw [hh]
      dsimp [α]
      linarith [neg_le_abs (heatDuhamel g 0 c z)]
    · dsimp only
      rw [sub_zero, abs_neg, abs_mul, abs_of_nonneg (hU r hr.1 x).1]
      exact mul_le_mul (by rw [← div_eq_mul_inv]; exact finitePointSource_potential_abs_bound hq hr.1 hv x)
        (hU r hr.1 x).2 (hU r hr.1 x).1 (div_nonneg hD (Real.sqrt_nonneg _))
  have hcomp (c : ℝ) (hc : 0 < c) (hcs : c < s) (hα : 0 ≤ α c) :
      E c s * heatKernel s (x - y) ≤ u (s, x) := by
    let L (r : ℝ) := -(D / Real.sqrt r * E c r)
    let p (z : ℝ × ℝ) := E c z.1 * heatKernel z.1 (z.2 - y)
    let w := u - p
    let g (z : ℝ × ℝ) := -(v z * u z)
    let j (z : ℝ × ℝ) := L z.1 * heatKernel z.1 (z.2 - y)
    let M := heatKernel c 0
    let B := D / Real.sqrt c
    let κ := B + 1
    have hB : 0 ≤ B := div_nonneg hD (Real.sqrt_nonneg _)
    have hκ : 0 < κ := by dsimp [κ]; linarith
    have hM : 0 ≤ M := heatKernel_nonneg _ _
    have hE : Continuous (E c) := by unfold E; fun_prop
    have hL : ContinuousOn L (Icc c s) :=
      (((continuousOn_const.div Real.continuous_sqrt.continuousOn
        (fun r hr => (Real.sqrt_pos.mpr (hc.trans_le hr.1)).ne')).mul hE.continuousOn)).neg
    have hd (r : ℝ) (hr : r ∈ Icc c s) : HasDerivAt (E c) (L r) r := by
      have hr₀ := hc.trans_le hr.1
      have hh := ((((Real.hasDerivAt_sqrt hr₀.ne').sub_const (Real.sqrt c)).const_mul (-2 * D)).exp).const_mul (α c)
      convert hh using 1
      dsimp [L, E]
      field_simp [(Real.sqrt_pos.mpr hr₀).ne']
    have hb (r : ℝ) (hr : c ≤ r) : E c r ∈ Icc 0 1 := by
      refine ⟨mul_nonneg hα (Real.exp_pos _).le, ?_⟩
      have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (show -2 * D ≤ 0 by linarith)
        (sub_nonneg.mpr (Real.sqrt_le_sqrt hr)))
      have ha : α c ≤ 1 := sub_le_self _ (by positivity)
      exact (mul_le_mul_of_nonneg_left h hα).trans (by simpa only [mul_one] using ha)
    have hvB (r : ℝ) (hr : c ≤ r) (z : ℝ) : v (r, z) ∈ Icc 0 B := by
      have hr₀ := hc.trans_le hr
      have h₀ := (hv.2.1 r hr₀ z).1
      exact ⟨h₀, (by simpa only [abs_of_nonneg h₀] using finitePointSource_potential_abs_bound hq hr₀ hv z :
        v (r, z) ≤ D / Real.sqrt r).trans
        (div_le_div_of_nonneg_left hD (Real.sqrt_pos.mpr hc) (Real.sqrt_le_sqrt hr))⟩
    have hp : Measurable p := (hE.measurable.comp measurable_fst).mul
      (measurable_heatKernel_parameters.comp (measurable_fst.prodMk (measurable_snd.sub_const y)))
    have hj : Measurable j :=
      (((measurable_const.div Real.continuous_sqrt.measurable).mul hE.measurable).neg.comp measurable_fst).mul
        (measurable_heatKernel_parameters.comp (measurable_fst.prodMk (measurable_snd.sub_const y)))
    have hg : Measurable g := (hv.1.mul hu).neg
    have hPb (r : ℝ) (hr : c ≤ r) (z : ℝ) : p (r, z) ∈ Icc 0 M := by
      have hh := (heatKernel_le_at_zero (hc.trans_le hr) (z - y)).trans (heatKernel_zero_antitone hc hr)
      exact ⟨mul_nonneg (hb r hr).1 (heatKernel_nonneg _ _),
        (mul_le_mul (hb r hr).2 hh (heatKernel_nonneg _ _) zero_le_one).trans_eq (one_mul _)⟩
    have huB (r : ℝ) (hr : c ≤ r) (z : ℝ) : |u (r, z)| ≤ M := by
      rw [abs_of_nonneg (hU r (hc.trans_le hr) z).1]
      exact (hU r (hc.trans_le hr) z).2.trans
        ((heatKernel_le_at_zero (hc.trans_le hr) _).trans (heatKernel_zero_antitone hc hr))
    have hgB (r : ℝ) (hr : c ≤ r) (z : ℝ) : |g (r, z)| ≤ B * M := by
      change |-(v (r, z) * u (r, z))| ≤ _
      rw [abs_neg, abs_mul, abs_of_nonneg (hvB r hr z).1]
      exact mul_le_mul (hvB r hr z).2 (huB r hr z) (abs_nonneg _) hB
    have hjB (r : ℝ) (hr : c ≤ r) (z : ℝ) : |j (r, z)| ≤ B * M := by
      have hcap : D / Real.sqrt r ≤ B :=
        div_le_div_of_nonneg_left hD (Real.sqrt_pos.mpr hc) (Real.sqrt_le_sqrt hr)
      change |-(D / Real.sqrt r * E c r) * heatKernel r (z - y)| ≤ _
      rw [neg_mul, abs_neg, mul_assoc, abs_of_nonneg
        (mul_nonneg (div_nonneg hD (Real.sqrt_nonneg _)) (hPb r hr z).1)]
      exact mul_le_mul hcap (hPb r hr z).2 (hPb r hr z).1 hB
    have hInit (z : ℝ) : 0 ≤ w (c, z) := by
      change 0 ≤ u (c, z) - E c c * heatKernel c (z - y)
      have he : E c c = α c := by simp [E]
      rw [sub_nonneg, he]
      exact hnear c hc z
    have hEq (r : ℝ) (hr : r ∈ Icc c s) (z : ℝ) : w (r, z) =
        heatFlow (fun x => w (c, x)) (r - c) z + heatDuhamel (fun p => g p - j p) c r z := by
      have hp' : p (r, z) = heatFlow (fun x => p (c, x)) (r - c) z +
          heatDuhamel j c r z := by
        have hh := scalarGaussian_mild (a := 0) hc hr.1
          (hL.mono (Icc_subset_Icc_right hr.2)) (fun r hr' => hd r ⟨hr'.1, hr'.2.trans hr.2⟩) y z
        simpa only [sub_zero] using hh
      have hu' : u (r, z) = heatFlow (fun x => u (c, x)) (r - c) z + heatDuhamel g c r z := by
        rcases hr.1.eq_or_lt with he | he
        · subst r
          simp [heatFlow, heatDuhamel]
        · exact finitePointSourceKilledHeatKernel_restart hq le_rfl hc he hv y z
      rw [heatDuhamel_sub_bounded hg hj (fun t ht => hgB t ht.1.le) (fun t ht => hjB t ht.1.le)]
      have he : heatFlow (fun x => w (c, x)) (r - c) z =
          heatFlow (fun x => u (c, x)) (r - c) z - heatFlow (fun x => p (c, x)) (r - c) z := by
        have hf : Measurable (fun x => u (c, x)) := hu.comp (measurable_const.prodMk measurable_id)
        have hk : Measurable (fun x => p (c, x)) := hp.comp (measurable_const.prodMk measurable_id)
        have h := heatFlow_add_bounded hf hk.neg (huB c le_rfl)
          (fun x => by rw [abs_neg, abs_of_nonneg (hPb c le_rfl x).1]; exact (hPb c le_rfl x).2) (r - c) z
        have hh := heatFlow_const_mul (fun x => p (c, x)) (-1) (r - c) z
        have hn : heatFlow (fun x => -p (c, x)) (r - c) z =
            -heatFlow (fun x => p (c, x)) (r - c) z := by simpa only [neg_one_mul] using hh
        rw [hn] at h
        simpa only [sub_eq_add_neg, w, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] using h
      change u (r, z) - p (r, z) = _
      rw [hu', hp', he]
      ring
    have hsmall : κ * ((1 - Real.exp (κ * (c - s))) / κ) < 1 := by
      calc
        _ = 1 - Real.exp (κ * (c - s)) := by field_simp
        _ < 1 := by linarith [Real.exp_pos (κ * (c - s))]
    have hWm : Measurable w := hu.sub hp
    have hwm' : Measurable (fun z => w (c, z)) :=
      hWm.comp (measurable_const.prodMk measurable_id)
    have hw₀ := mildHeat_nonneg_of_dampedKilling hwm' hInit hWm (hg.sub hj)
      hcs.le hκ hκ.le (add_nonneg (mul_nonneg hB hM) (mul_nonneg hB hM)) hsmall
      (fun z => (abs_sub _ _).trans (add_le_add (huB c le_rfl z)
        (by rw [abs_of_nonneg (hPb c le_rfl z).1]; exact (hPb c le_rfl z).2)))
      (fun r hr z => (abs_sub _ _).trans (add_le_add (huB r hr.1 z)
        (by rw [abs_of_nonneg (hPb r hr.1 z).1]; exact (hPb r hr.1 z).2)))
      (fun r hr z => (abs_sub _ _).trans (add_le_add (hgB r hr.1.le z) (hjB r hr.1.le z))) hEq
      (fun r hr z => ⟨sub_nonneg.mpr ((hvB r hr.1.le z).2.trans (by dsimp [κ]; linarith)),
        sub_le_self _ (hvB r hr.1.le z).1⟩)
      (fun r hr z => by
        have h := finitePointSource_potential_abs_bound hq (hc.trans hr.1) hv z
        rw [abs_of_nonneg (hvB r hr.1.le z).1] at h
        have h' := mul_le_mul_of_nonneg_right h (hPb r hr.1.le z).1
        change -(v (r, z) * (u (r, z) - p (r, z))) ≤
          -(v (r, z) * u (r, z)) - L r * heatKernel r (z - y)
        change v (r, z) * p (r, z) ≤ (D / Real.sqrt r) * p (r, z) at h'
        dsimp only [L, p] at h' ⊢
        linarith)
      s ⟨hcs.le, le_rfl⟩ x
    exact sub_nonneg.mp hw₀
  have hα : Continuous α := by dsimp [α]; fun_prop
  have hgood : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c < s ∧ 0 ≤ α c := by
    have hsm : ∀ᶠ c in 𝓝 (0 : ℝ), c < s := gt_mem_nhds hs
    have hal : ∀ᶠ c in 𝓝 (0 : ℝ), 0 < α c :=
      (hα.continuousAt (x := (0 : ℝ))) (lt_mem_nhds (show 0 < α 0 by simp [α]))
    filter_upwards [self_mem_nhdsWithin, hsm.filter_mono nhdsWithin_le_nhds,
      hal.filter_mono nhdsWithin_le_nhds] with c hc hcs hh
    exact ⟨hc, hcs, hh.le⟩
  have hm : Continuous (fun c => E c s * heatKernel s (x - y)) := by unfold E α; fun_prop
  have ht := hm.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Ioi 0)
  have hle := le_of_tendsto ht (hgood.mono fun c hc => hcomp c hc.1 hc.2.1 hc.2.2)
  simpa [E, α, D] using hle

/-- The bound at the exact starting time for the archived compact
spectral lower estimate. -/
theorem finitePointSourceKilledHeatKernel_inverseSquare_lower {q : ℝ} (hq : 0 < q)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (y x : ℝ) :
    Real.exp (-(2 / Real.sqrt (2 * Real.pi))) * heatKernel ((q ^ 2)⁻¹) (x - y) ≤
      finitePointSourceKilledHeatKernel v 0 ((q ^ 2)⁻¹) y x := by
  have h := finitePointSourceKilledHeatKernel_zero_lower hq.le (inv_pos.mpr (sq_pos_of_pos hq)) hv y x
  have hE : -2 * (q / Real.sqrt (2 * Real.pi)) * Real.sqrt ((q ^ 2)⁻¹) =
      -(2 / Real.sqrt (2 * Real.pi)) := by
    rw [Real.sqrt_inv, Real.sqrt_sq hq.le]
    field_simp [hq.ne']
  rwa [hE] at h

end SBM
