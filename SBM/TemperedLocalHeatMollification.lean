import SBM.LocalHeatMollifier
import SBM.TemperedLocalHeatMaximum
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.ProjIcc

open MeasureTheory Set Filter Topology Metric

namespace SBM

/-- Rational local weak heat identities against the countable
mollifier tests suffice for a tempered field's upper maximum principle. -/
theorem tempered_nonpos_of_rational_local_heat (u : ℝ → ℝ → ℝ)
    (hC : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hInit : ∀ x, u 0 x ≤ 0)
    (hGrowth : ∀ T ≥ 0, ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x,
      u t x ≤ M * Real.exp (|x| / 2))
    (hWeak : ∀ (a b c d x : ℚ) (n : ℕ), 0 ≤ a → a ≤ b → c ≤ d →
      tsupport (localHeatTest n x) ⊆ Icc (c : ℝ) (d : ℝ) →
      (∀ t ∈ Icc (a : ℝ) (b : ℝ), ∀ y ∈ Icc (c : ℝ) (d : ℝ), 0 < u t y) →
      (∫ y, localHeatTest n x y * u b y) - (∫ y, localHeatTest n x y * u a y) =
        (1 / 2) * ∫ t in (a : ℝ)..(b : ℝ), ∫ y,
          deriv (deriv (localHeatTest n x)) y * u t y) :
    ∀ t ≥ 0, ∀ x, u t x ≤ 0 := by
  apply tempered_nonpos_of_local_heat_approximations u hInit hGrowth
  intro T R ε hT hR hε
  let A := Icc (0 : ℝ) (T + 1)
  let B := Icc (-R - 1) (R + 1)
  have hA : (0 : ℝ) ≤ T + 1 := by linarith
  have hB : -R - 1 ≤ R + 1 := by linarith
  have hCompact : IsCompact (A ×ˢ B) := isCompact_Icc.prod isCompact_Icc
  let U (t x : ℝ) := u (projIcc 0 (T + 1) hA t) (projIcc (-R - 1) (R + 1) hB x)
  have hUC : Continuous (fun p : ℝ × ℝ => U p.1 p.2) :=
    hC.comp (((continuous_subtype_val.comp (continuous_projIcc (h := hA))).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_projIcc (h := hB))).comp continuous_snd))
  have hSame (t x : ℝ) (ht : t ∈ A) (hx : x ∈ B) : U t x = u t x := by
    simp [U, projIcc_of_mem hA ht, projIcc_of_mem hB hx]
  obtain ⟨M, hM⟩ := (hCompact.image hC.abs).bddAbove
  have hUB (t x : ℝ) : |U t x| ≤ M := by
    apply hM
    exact ⟨((projIcc 0 (T + 1) hA t : ℝ), (projIcc (-R - 1) (R + 1) hB x : ℝ)),
      ⟨(projIcc 0 (T + 1) hA t).property, (projIcc (-R - 1) (R + 1) hB x).property⟩, rfl⟩
  obtain ⟨δ, hδ, hOsc⟩ := Metric.uniformContinuousOn_iff.mp
    (hCompact.uniformContinuousOn_of_continuous hC.continuousOn) (ε / 2) (by positivity)
  let ρ := min δ 1
  have hρ : 0 < ρ := lt_min hδ zero_lt_one
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρ₁ : ρ ≤ 1 := min_le_right _ _
  obtain ⟨n, hn⟩ := (((tendsto_localHeatBump_radius.eventually
    (gt_mem_nhds (show (0 : ℝ) < ρ / 4 by positivity)))).exists)
  have hn' : (localHeatBump n).rOut < ρ / 4 := hn
  let θ := localHeatMollifier n
  let v := spatialTestConvolution U θ
  have hθ := localHeatMollifier_contDiff n
  have hθs := localHeatMollifier_compact n
  have hvi := hθ.continuous.integrable_of_hasCompactSupport (μ := volume) hθs
  have htA (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ A := ⟨ht.1, by linarith [ht.2]⟩
  have hxB (x : ℝ) (hx : x ∈ Icc (-R) R) (y : ℝ) (hy : dist y x < ρ) : y ∈ B := by
    rw [Real.dist_eq, abs_lt] at hy
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  refine ⟨v, (continuous_spatialTestConvolution hUC hθ.continuous hvi hUB).continuousOn,
    ?_, ?_, ?_⟩
  · intro t _
    let ψ := deriv θ
    let ζ := deriv ψ
    have hψ : Continuous ψ := by
      simpa only [ψ, iteratedDeriv_succ, iteratedDeriv_zero] using
        hθ.continuous_iteratedDeriv 1 (by decide)
    have hζ : Continuous ζ := by
      simpa only [ζ, ψ, iteratedDeriv_succ, iteratedDeriv_zero] using
        hθ.continuous_iteratedDeriv 2 le_rfl
    have hs (x : ℝ) := hasDerivAt_spatialTestConvolution
      (hUC.comp (continuous_const.prodMk continuous_id)) (hUB t)
      hθ.continuous hψ (fun y => (hθ.differentiable (by decide) y).hasDerivAt) hθs hθs.deriv x
    refine ⟨fun x => (hs x).differentiableAt, ?_⟩
    rw [show deriv (v t) = spatialTestConvolution U ψ t from funext fun x => (hs x).deriv]
    have hψd : Differentiable ℝ ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hθ).2.2).1
    intro x
    exact (hasDerivAt_spatialTestConvolution (hUC.comp (continuous_const.prodMk continuous_id))
      (hUB t) hψ hζ (fun y => (hψd y).hasDerivAt) hθs.deriv hθs.deriv.deriv x).differentiableAt
  · intro t ht x hx
    have hxB' := hxB x hx x (by simpa using hρ)
    rw [← hSame t x (htA t ht) hxB']
    refine abs_spatialTestConvolution_mollifier_sub_le n
      (hUC.comp (continuous_const.prodMk continuous_id)) (fun y hy => ?_)
    have hy' : dist y x < ρ := (mem_ball.mp hy).trans (by linarith)
    have hyB := hxB x hx y hy'
    have hD : dist (t, y) (t, x) < δ := by rw [dist_prod_same_left]; exact hy'.trans_le hρδ
    have h := hOsc (t, y) ⟨htA t ht, hyB⟩ (t, x) ⟨htA t ht, hxB'⟩ hD
    rw [hSame t y (htA t ht) hyB, hSame t x (htA t ht) hxB']
    rw [Real.dist_eq] at h
    linarith
  · intro t ht x hx hu
    have hx' : x ∈ Icc (-R) R := Ioo_subset_Icc_self hx
    obtain ⟨a, ha, hat⟩ := exists_rat_btwn
      (show max 0 (t - ρ) < t from max_lt ht.1 (by linarith))
    obtain ⟨b, htb, hb⟩ := exists_rat_btwn
      (show t < min (T + 1) (t + ρ) from lt_min (by linarith [ht.2]) (by linarith))
    obtain ⟨c, hc, hcx⟩ := exists_rat_btwn (show x - ρ < x - ρ / 2 by linarith)
    obtain ⟨d, hxd, hd⟩ := exists_rat_btwn (show x + ρ / 2 < x + ρ by linarith)
    have hcd : c ≤ d := by exact_mod_cast (show (c : ℝ) ≤ d by linarith)
    have ha₀ : 0 ≤ a := by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt ha))
    have hts (s : ℝ) (hs : s ∈ Icc (a : ℝ) (b : ℝ)) : s ∈ A ∧ dist s t < ρ := by
      refine ⟨⟨(le_max_left _ _).trans (ha.le.trans hs.1),
        hs.2.trans (hb.le.trans (min_le_left _ _))⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right (0 : ℝ) (t - ρ), hs.1]
      · linarith [min_le_right (T + 1) (t + ρ), hs.2]
    have hxs (y : ℝ) (hy : y ∈ Icc (c : ℝ) (d : ℝ)) : y ∈ B ∧ dist y x < ρ := by
      have hD : dist y x < ρ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      exact ⟨hxB x hx' y hD, hD⟩
    have hPositive (s : ℝ) (hs : s ∈ Icc (a : ℝ) (b : ℝ))
        (y : ℝ) (hy : y ∈ Icc (c : ℝ) (d : ℝ)) : 0 < u s y := by
      have hD : dist (s, y) (t, x) < δ := by
        rw [Prod.dist_eq]
        exact (max_lt (hts s hs).2 (hxs y hy).2).trans_le hρδ
      have h := hOsc (s, y) ⟨(hts s hs).1, (hxs y hy).1⟩
        (t, x) ⟨htA t ⟨ht.1.le, ht.2⟩, hxB x hx' x (by simpa using hρ)⟩ hD
      rw [Real.dist_eq] at h
      have he := (abs_lt.mp h).1
      linarith
    have hLocal : ∀ r y : ℚ, (r : ℝ) ∈ Ioo (a : ℝ) (b : ℝ) →
        (y : ℝ) ∈ Ioo (x - ρ / 4) (x + ρ / 4) →
        spatialTestConvolution U θ r y = spatialTestConvolution U θ a y + (1 / 2 : ℝ) *
          ∫ s in (a : ℝ)..(r : ℝ), spatialTestConvolution U (deriv (deriv θ)) s y := by
      intro r y hr hy
      have har : a ≤ r := by exact_mod_cast hr.1.le
      have hs : tsupport (localHeatTest n y) ⊆ Icc (c : ℝ) (d : ℝ) := by
        intro z hz
        have hD := localHeatTest_tsupport n y hz
        rw [mem_closedBall, Real.dist_eq, abs_le] at hD
        exact ⟨by linarith [hy.1, hD.1], by linarith [hy.2, hD.2]⟩
      have hS₂ : tsupport (deriv (deriv (localHeatTest n y))) ⊆ Icc (c : ℝ) (d : ℝ) := by
        apply closure_minimal (support_deriv_subset.trans _) isClosed_Icc
        exact closure_minimal (support_deriv_subset.trans hs) isClosed_Icc
      have hEq (φ : ℝ → ℝ) (hφ : tsupport φ ⊆ Icc (c : ℝ) (d : ℝ))
          (s : ℝ) (hS : s ∈ Icc (a : ℝ) (b : ℝ)) :
          (∫ z, φ z * U s z) = ∫ z, φ z * u s z := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          change φ z * U s z = φ z * u s z
          by_cases hz : z ∈ Icc (c : ℝ) (d : ℝ)
          · rw [hSame s z (hts s hS).1 (hxs z hz).1]
          · rw [image_eq_zero_of_notMem_tsupport (fun he => hz (hφ he)), zero_mul, zero_mul]
      have hGrad (s : ℝ) (hS : s ∈ Icc (a : ℝ) (b : ℝ)) :
          spatialTestConvolution U (deriv (deriv θ)) s y =
            ∫ z, deriv (deriv (localHeatTest n y)) z * u s z := by
        change (∫ z, deriv (deriv (localHeatMollifier n)) ((y : ℝ) - z) * U s z) =
          ∫ z, deriv (deriv (localHeatTest n y)) z * u s z
        simp_rw [← localHeatTest_second n (y : ℝ)]
        exact hEq _ hS₂ s hS
      have h := hWeak a r c d y n ha₀ har hcd hs
        (fun s hS => hPositive s ⟨hS.1, hS.2.trans hr.2.le⟩)
      have hTime :
          (∫ s in (a : ℝ)..(r : ℝ), spatialTestConvolution U (deriv (deriv θ)) s y) =
            ∫ s in (a : ℝ)..(r : ℝ), ∫ z, deriv (deriv (localHeatTest n y)) z * u s z := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hr.1.le]
        exact fun s hS => hGrad s ⟨hS.1, hS.2.trans hr.2.le⟩
      change (∫ z, localHeatTest n y z * U r z) =
        (∫ z, localHeatTest n y z * U a z) + _
      rw [hEq _ hs _ ⟨hr.1.le, hr.2.le⟩, hEq _ hs _ ⟨le_rfl, hat.le.trans htb.le⟩, hTime]
      linarith
    exact (spatialTestConvolution_hasDerivAt_of_rational_heat hUC hθ hθs hUB hLocal
      ⟨hat, htb⟩ (show x ∈ Ioo (x - ρ / 4) (x + ρ / 4) from ⟨by linarith, by linarith⟩)).hasDerivWithinAt

end SBM
