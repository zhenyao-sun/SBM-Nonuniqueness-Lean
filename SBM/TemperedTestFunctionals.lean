import SBM.TemperedPathPolish
import SBM.Coefficient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set Topology MeasureTheory

namespace SBM

/-- Space-time value of a path, extended to negative times by its time-zero value. -/
noncomputable def TemperedPathSpace.testedValue (u : TemperedPathSpace) (t x : ℝ) : ℝ :=
  u.toSurface.asPath t x

/-- The path topology gives jointly continuous evaluation in path, time and space. -/
theorem TemperedPathSpace.continuous_testedValue :
    Continuous (fun p : TemperedPathSpace × (ℝ × ℝ) ↦ p.1.testedValue p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨n, hn⟩ := exists_nat_gt (max p.2.1 0)
  let Q : (ℝ × ℝ) → TemperedSlab n := fun q ↦
    (⟨min (max q.1 0) n, ⟨le_min (le_max_right _ _) (by positivity), min_le_right _ _⟩⟩, q.2)
  have hQ : Continuous Q :=
    (((continuous_fst.max continuous_const).min continuous_const).subtype_mk _).prodMk
      continuous_snd
  have hcoord : Continuous fun u : TemperedPathSpace ↦ (u.val n).toBCF :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
      ((continuous_apply n : Continuous fun g : TemperedSlabSequence ↦ g n).comp continuous_subtype_val)
  have heval : Continuous (fun q : TemperedPathSpace × (ℝ × ℝ) ↦
      q.1.val n (Q q.2)) :=
    BoundedContinuousFunction.continuous_eval.comp
      ((hcoord.comp continuous_fst).prodMk (hQ.comp continuous_snd))
  have hc : Continuous (fun q : TemperedPathSpace × (ℝ × ℝ) ↦
      Real.exp (temperedPathExponent n * |q.2.2|) * q.1.val n (Q q.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_snd.comp continuous_snd).abs)).mul heval
  refine hc.continuousAt.congr ?_
  filter_upwards [(isOpen_lt ((continuous_fst.comp continuous_snd).max continuous_const)
    continuous_const).mem_nhds hn] with q hq
  let z : TemperedSlab n := Q q.2
  have hz := q.1.weighted_eval_eq_coordinate n z
  dsimp only [TemperedPathSpace.testedValue, TemperedSurface.asPath, TemperedPathSpace.toSurface,
    ContinuousMap.coe_mk]
  have he := congrArg (fun a : ℝ ↦ Real.exp (temperedPathExponent n * |q.2.2|) * a) hz
  have hcancel : Real.exp (temperedPathExponent n * |q.2.2|) *
      Real.exp (-temperedPathExponent n * |q.2.2|) = 1 := by
    rw [← Real.exp_add]
    simp
  dsimp only at he
  rw [← mul_assoc, show z.2 = q.2.2 from rfl, hcancel, one_mul] at he
  have hq' : max q.2.1 0 ≤ (n : ℝ) := hq.le
  have hzcoord : ((⟨z.1, z.1.property.1⟩, z.2) : TemperedSurfaceDomain) =
      (⟨max q.2.1 0, mem_Ici.mpr (le_max_right _ _)⟩, q.2.2) :=
    Prod.ext (Subtype.ext (min_eq_left hq')) rfl
  rw [hzcoord] at he
  exact he.symm

/-- Uniform weighted control on a finite time slab bounds each unweighted
space-time evaluation on that slab. -/
theorem TemperedPathSpace.abs_testedValue_sub_le_weightedSup
    (u v : TemperedPathSpace) {T μ t : ℝ} (hμ : 0 < μ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    |u.testedValue t x - v.testedValue t x| ≤ Real.exp (μ * |x|) *
      weightedSup μ T (fun s y ↦ u.testedValue s y - v.testedValue s y) := by
  obtain ⟨B, _, hB⟩ := u.uniformGrowth_toSurface.bound T hμ
  obtain ⟨C, _, hC⟩ := v.uniformGrowth_toSurface.bound T hμ
  let w : TemperedSlab T → ℝ := fun p ↦
    weight μ (fun y ↦ u.testedValue p.1 y - v.testedValue p.1 y) p.2
  have hw : BddAbove (range w) := by
    refine ⟨B + C, forall_mem_range.mpr fun p ↦ ?_⟩
    have hu := hB u.toSurface (mem_singleton _) (⟨p.1, p.1.property.1⟩, p.2) p.1.property.2
    have hv := hC v.toSurface (mem_singleton _) (⟨p.1, p.1.property.1⟩, p.2) p.1.property.2
    have hsum := add_le_add hu hv
    simp only [w, weight, TemperedPathSpace.testedValue, TemperedSurface.asPath_of_nonneg _
      p.1.property.1]
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_nonneg _)).trans
      (by simpa only [mul_add] using hsum)
  have h := mul_le_mul_of_nonneg_left (le_ciSup hw (⟨t, ht⟩, x))
    (Real.exp_nonneg (μ * |x|))
  change Real.exp (μ * |x|) * (Real.exp (-μ * |x|) *
    |u.testedValue t x - v.testedValue t x|) ≤ _ at h
  simpa [← mul_assoc, ← Real.exp_add] using h

/-- Square root has a global half-Hölder modulus, including at zero.
Lean's square root is zero on the negative half-line. -/
theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub (a b : ℝ) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have ordered {x y : ℝ} (hxy : x ≤ y) :
      |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt (y - x) := by
    by_cases hx : 0 ≤ x
    · have hs := regularizedCoeff_sq_sub_le (η := 0) le_rfl hx (hx.trans hxy)
      simp only [regularizedCoeff, max_eq_left hx, max_eq_left (hx.trans hxy), add_zero,
        Real.sqrt_zero, sub_zero, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hs
      exact Real.abs_le_sqrt hs
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx), zero_sub, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith : y ≤ y - x)
  rcases le_total a b with h | h
  · simpa only [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using ordered h
  · simpa only [abs_sub_comm (Real.sqrt b) (Real.sqrt a),
      abs_of_nonneg (sub_nonneg.mpr h)] using ordered h

private theorem continuous_compact_setIntegral {A Y : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {m : Measure Y} [IsLocallyFiniteMeasure m] {K : Set Y} (hK : IsCompact K)
    {f : A → Y → ℝ} (hf : Continuous fun p : A × Y ↦ f p.1 p.2) :
    Continuous fun a ↦ ∫ y in K, f a y ∂m := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨B, hB⟩ := (hK.image (hf.comp (continuous_const.prodMk continuous_id)).norm).bddAbove
  let U : Set (A × Y) := {p | ‖f p.1 p.2‖ < B + 1}
  have hU : IsOpen U := isOpen_lt hf.norm continuous_const
  have hs : ({a} : Set A) ×ˢ K ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x = a := hx
    subst x
    exact (hB (mem_image_of_mem _ hy)).trans_lt (by linarith)
  obtain ⟨V, W, hV, _, haV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hs
  letI : IsFiniteMeasure (m.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := m)⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B + 1)
    (Eventually.of_forall fun x ↦
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [hV.mem_nhds (haV (mem_singleton _))] with x hx
    refine (ae_restrict_mem₀ hK.measurableSet.nullMeasurableSet).mono fun y hy ↦ ?_
    have hxy : (x, y) ∈ U := hVW ⟨hx, hKW hy⟩
    exact (show ‖f x y‖ < B + 1 from hxy).le
  · exact (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Joint continuity of a field pairing over a fixed compact spatial set. -/
theorem continuous_testedPathPairing_on {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) {K : Set ℝ} (hK : IsCompact K) :
    Continuous (fun p : TemperedPathSpace × ℝ =>
      ∫ x in K, φ x * θ (p.1.testedValue p.2 x)) := by
  have hArg : Continuous (fun p : (TemperedPathSpace × ℝ) × ℝ => (p.1.1, (p.1.2, p.2))) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hV := TemperedPathSpace.continuous_testedValue.comp hArg
  change Continuous (fun p : (TemperedPathSpace × ℝ) × ℝ => p.1.1.testedValue p.1.2 p.2) at hV
  have hW : Continuous (fun p : (TemperedPathSpace × ℝ) × ℝ => φ p.2) := hφ.comp continuous_snd
  have hθV := hθ.comp hV
  change Continuous (fun p : (TemperedPathSpace × ℝ) × ℝ => θ (p.1.1.testedValue p.1.2 p.2)) at hθV
  exact continuous_compact_setIntegral (m := volume)
    (f := fun (p : TemperedPathSpace × ℝ) (x : ℝ) => φ x * θ (p.1.testedValue p.2 x))
    hK (hW.mul hθV)

/-- Pair the transformed field with a spatial test. The archived cases use
the identity and square root as the transformation. -/
noncomputable def testedPathPairing (θ φ : ℝ → ℝ) (u : TemperedPathSpace) (t : ℝ) : ℝ :=
  ∫ x, φ x * θ (u.testedValue t x)

/-- Pairings with compactly supported continuous tests depend continuously on
the tempered path and on time. -/
theorem continuous_testedPathPairing {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Continuous (fun p : TemperedPathSpace × ℝ ↦ testedPathPairing θ φ p.1 p.2) := by
  have harg : Continuous (fun p : (TemperedPathSpace × ℝ) × ℝ ↦ (p.1.1, (p.1.2, p.2))) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hv := TemperedPathSpace.continuous_testedValue.comp harg
  change Continuous (fun p : (TemperedPathSpace × ℝ) × ℝ ↦ p.1.1.testedValue p.1.2 p.2) at hv
  have hw : Continuous (fun p : (TemperedPathSpace × ℝ) × ℝ ↦ φ p.2) :=
    hφ.comp continuous_snd
  have hθv := hθ.comp hv
  change Continuous (fun p : (TemperedPathSpace × ℝ) × ℝ ↦
    θ (p.1.1.testedValue p.1.2 p.2)) at hθv
  have hf := hw.mul hθv
  have hcont := continuous_compact_setIntegral (m := volume)
    (f := fun (p : TemperedPathSpace × ℝ) x ↦ φ x * θ (p.1.testedValue p.2 x)) hφc hf
  refine hcont.congr ?_
  intro p
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    change φ x * θ (p.1.testedValue p.2 x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])

/-- Time-integrated spatial pairing on the archived finite interval. -/
noncomputable def testedPathTimeIntegral (θ φ : ℝ → ℝ) (T : ℝ) (u : TemperedPathSpace) : ℝ :=
  ∫ t in Icc (0 : ℝ) T, testedPathPairing θ φ u t

theorem testedPathTimeIntegral_eq_intervalIntegral (θ φ : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u : TemperedPathSpace) :
    testedPathTimeIntegral θ φ T u = ∫ t in (0 : ℝ)..T, testedPathPairing θ φ u t := by
  rw [testedPathTimeIntegral, intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]

theorem continuous_testedPathTimeIntegral {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (T : ℝ) :
    Continuous (testedPathTimeIntegral θ φ T) :=
  continuous_compact_setIntegral isCompact_Icc (continuous_testedPathPairing hθ hφ hφc)

theorem continuous_testedPathPairing_indicator_Ioc {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (a b : ℝ) :
    Continuous (fun p : TemperedPathSpace × ℝ => testedPathPairing θ ((Ioc a b).indicator φ) p.1 p.2) := by
  refine (continuous_testedPathPairing_on hθ hφ (K := Icc a b) isCompact_Icc).congr ?_
  intro p
  unfold testedPathPairing
  rw [integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioc]
  exact integral_congr_ae (ae_of_all _ fun x => indicator_mul_left _ _ _)

/-- A spatial indicator of a finite interval leaves the integrated
path test continuous. Lebesgue measure ignores the endpoints. -/
theorem continuous_testedPathTimeIntegral_indicator_Ioc {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (a b T : ℝ) :
    Continuous (testedPathTimeIntegral θ ((Ioc a b).indicator φ) T) :=
  continuous_compact_setIntegral isCompact_Icc (continuous_testedPathPairing_indicator_Ioc hθ hφ a b)

theorem continuousOn_testedPathTimeIntegral_indicator_Ioc_time {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (a b : ℝ) (u : TemperedPathSpace) :
    ContinuousOn (fun t => testedPathTimeIntegral θ ((Ioc a b).indicator φ) t u) (Ici (0 : ℝ)) := by
  have hPair := (continuous_testedPathPairing_indicator_Ioc hθ hφ a b).comp
    (show Continuous (fun t : ℝ => (u, t)) from continuous_const.prodMk continuous_id)
  change Continuous (testedPathPairing θ ((Ioc a b).indicator φ) u) at hPair
  have hPrimitive : Continuous (fun t : ℝ => ∫ r in (0 : ℝ)..t, testedPathPairing θ ((Ioc a b).indicator φ) u r) :=
    intervalIntegral.continuous_primitive (μ := volume) (fun a b => hPair.intervalIntegrable a b) 0
  exact hPrimitive.continuousOn.congr fun _ ht => testedPathTimeIntegral_eq_intervalIntegral _ _ ht u

/-- The deterministic tested martingale term after removing the source. -/
noncomputable def testedPathDrift (φ φ₂ : ℝ → ℝ) (initial T : ℝ) (u : TemperedPathSpace) : ℝ :=
  testedPathPairing id φ u T - initial - (1 / 2) * testedPathTimeIntegral id φ₂ T u

theorem continuous_testedPathDrift {φ φ₂ : ℝ → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ₂ : Continuous φ₂) (hφ₂c : HasCompactSupport φ₂) (initial T : ℝ) :
    Continuous (testedPathDrift φ φ₂ initial T) :=
  (((continuous_testedPathPairing continuous_id hφ hφc).comp
    (continuous_id.prodMk continuous_const)).sub continuous_const).sub
    (continuous_const.mul (continuous_testedPathTimeIntegral continuous_id hφ₂ hφ₂c T))

/-- The square compensator in its linear form `∫ φ² u`. -/
noncomputable def testedPathSquareCompensator (φ : ℝ → ℝ) (T : ℝ) (u : TemperedPathSpace) : ℝ :=
  testedPathTimeIntegral id (fun x ↦ φ x ^ 2) T u

theorem continuous_testedPathSquareCompensator {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (T : ℝ) :
    Continuous (testedPathSquareCompensator φ T) :=
  continuous_testedPathTimeIntegral continuous_id (hφ.pow 2) (by simpa [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ))) T

/-- The field–noise cross compensator `∫ φ e sqrt(u)`. -/
noncomputable def testedPathCrossCompensator (φ e : ℝ → ℝ) (T : ℝ) (u : TemperedPathSpace) : ℝ :=
  testedPathTimeIntegral Real.sqrt (fun x ↦ φ x * e x) T u

theorem continuous_testedPathCrossCompensator {φ e : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (he : Continuous e) (T : ℝ) :
    Continuous (testedPathCrossCompensator φ e T) :=
  continuous_testedPathTimeIntegral Real.continuous_sqrt (hφ.mul he) (hφc.mul_right : HasCompactSupport (φ * e)) T

/-- On the nonnegative paths, the linear square compensator is the square-root bracket. -/
theorem testedPathSquareCompensator_eq_integral_sq (φ : ℝ → ℝ) (T : ℝ) (u : TemperedPathSpace)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u.testedValue t x) :
    testedPathSquareCompensator φ T u =
      ∫ t in Icc (0 : ℝ) T, ∫ x, (φ x * Real.sqrt (u.testedValue t x)) ^ 2 := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply integral_congr_ae
  filter_upwards with x
  simp only [id_eq, mul_pow, Real.sq_sqrt (hu t ht x)]

private theorem integrable_testedPathIntegrand {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (u : TemperedPathSpace) (t : ℝ) :
    Integrable (fun x ↦ φ x * θ (u.testedValue t x)) := by
  have harg : Continuous (fun x : ℝ ↦ (u, (t, x))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hv := TemperedPathSpace.continuous_testedValue.comp harg
  change Continuous (fun x ↦ u.testedValue t x) at hv
  exact (hφ.mul (hθ.comp hv)).integrable_of_hasCompactSupport
    (hφc.mul_right : HasCompactSupport (φ * fun x ↦ θ (u.testedValue t x)))

private theorem continuous_testedPathPairing_time {θ φ : ℝ → ℝ} (hθ : Continuous θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (u : TemperedPathSpace) :
    Continuous (testedPathPairing θ φ u) := by
  have harg : Continuous (fun t : ℝ ↦ (u, t)) := continuous_const.prodMk continuous_id
  have h := (continuous_testedPathPairing hθ hφ hφc).comp harg
  exact h

theorem testedPathTimeIntegral_abs_sub_le {θ ψ ζ φ : ℝ → ℝ}
    (hθ : Continuous θ) (hψ : Continuous ψ) (hζ : Continuous ζ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (T c : ℝ) (u : TemperedPathSpace)
    (h : ∀ t ∈ Icc 0 T, ∀ x, |θ (u.testedValue t x) - ψ (u.testedValue t x)| ≤
      c * ζ (u.testedValue t x)) :
    |testedPathTimeIntegral θ φ T u - testedPathTimeIntegral ψ φ T u| ≤
      c * testedPathTimeIntegral ζ (fun x ↦ |φ x|) T u := by
  have hφabs : HasCompactSupport (fun x ↦ |φ x|) := hφc.norm
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖testedPathPairing θ φ u t - testedPathPairing ψ φ u t‖ ≤
        c * testedPathPairing ζ (fun x ↦ |φ x|) u t := by
    unfold testedPathPairing
    rw [← integral_sub (integrable_testedPathIntegrand hθ hφ hφc u t)
      (integrable_testedPathIntegrand hψ hφ hφc u t), ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((integrable_testedPathIntegrand hζ hφ.abs hφabs u t).const_mul c)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (h t ht x) (abs_nonneg _)).trans_eq (by ring)
  unfold testedPathTimeIntegral
  have hθI : IntegrableOn (testedPathPairing θ φ u) (Icc 0 T) volume :=
    (continuous_testedPathPairing_time hθ hφ hφc u).integrableOn_Icc
  have hψI : IntegrableOn (testedPathPairing ψ φ u) (Icc 0 T) volume :=
    (continuous_testedPathPairing_time hψ hφ hφc u).integrableOn_Icc
  have hζI : IntegrableOn (testedPathPairing ζ (fun x ↦ |φ x|) u) (Icc 0 T) volume :=
    (continuous_testedPathPairing_time hζ hφ.abs hφabs u).integrableOn_Icc
  rw [← integral_sub hθI hψI, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hζI.const_mul c)
    ((ae_restrict_mem measurableSet_Icc).mono htime)

private theorem continuous_regularizedCoeff_for_test (η : ℝ) :
    Continuous (regularizedCoeff η) :=
  (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub
    continuous_const

/-- The regularized cross-compensator error has the archived uniform
`T sqrt(η) ∫ |φ e|` bound on nonnegative paths. -/
theorem testedPathCrossCompensator_regularization_error {φ e : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (he : Continuous e)
    {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η) (u : TemperedPathSpace)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u.testedValue t x) :
    |testedPathCrossCompensator φ e T u -
        testedPathTimeIntegral (regularizedCoeff η) (fun x ↦ φ x * e x) T u| ≤
      T * Real.sqrt η * ∫ x, |φ x * e x| := by
  have h := testedPathTimeIntegral_abs_sub_le Real.continuous_sqrt
    (continuous_regularizedCoeff_for_test η) (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
    (hφ.mul he) (hφc.mul_right : HasCompactSupport (φ * e)) T (Real.sqrt η) u
    (fun t ht x ↦ by
      obtain ⟨h₀, h₁⟩ := sqrt_sub_regularizedCoeff_bounds hη (hu t ht x)
      simpa [abs_of_nonneg h₀] using h₁)
  refine h.trans_eq ?_
  unfold testedPathTimeIntegral testedPathPairing
  simp [max_eq_left hT]
  ring

/-- The regularized square-compensator error is controlled by the local
square-root moment, with the archived factor `2 sqrt(η)`. -/
theorem testedPathSquareCompensator_regularization_error {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {T η : ℝ} (hη : 0 ≤ η) (u : TemperedPathSpace)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u.testedValue t x) :
    |testedPathSquareCompensator φ T u -
        testedPathTimeIntegral (fun z ↦ regularizedCoeff η z ^ 2) (fun x ↦ φ x ^ 2) T u| ≤
      (2 * Real.sqrt η) * testedPathTimeIntegral Real.sqrt (fun x ↦ φ x ^ 2) T u := by
  have h := testedPathTimeIntegral_abs_sub_le continuous_id
    ((continuous_regularizedCoeff_for_test η).pow 2) Real.continuous_sqrt
    (hφ.pow 2) (by simpa [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ)))
    T (2 * Real.sqrt η) u (fun t ht x ↦ by
      have hz := hu t ht x
      have hgap := (sqrt_sub_regularizedCoeff_bounds hη hz).1
      rw [id_eq, abs_of_nonneg (sub_nonneg.mpr (regularizedCoeff_sq_le hη hz)),
        regularizedCoeff_sq hη hz]
      have hle := mul_le_mul_of_nonneg_left (sub_nonneg.mp hgap)
        (show 0 ≤ 2 * Real.sqrt η by positivity)
      linarith)
  simpa only [testedPathSquareCompensator, abs_of_nonneg (sq_nonneg (φ _))] using h

end SBM
