import SBM.SelectionProposalFrequency
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace SBM.SelectionLaplaceMoments

/-- Differentiation of a weighted one-variable Laplace transform from
the right. Only the first weighted moment is needed, including at zero. -/
theorem laplace_hasDerivWithinAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A Y : Ω → ℝ} (hA : Integrable A μ) (hY : Measurable Y)
    (hY₀ : ∀ᵐ p ∂μ, 0 ≤ Y p) (hAY : Integrable (fun p => A p * Y p) μ)
    {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt (fun s => ∫ p, A p * Real.exp (-(s * Y p)) ∂μ)
      (-(∫ p, A p * Y p * Real.exp (-(a * Y p)) ∂μ)) (Ici a) a := by
  let F (s : ℝ) (p : Ω) := A p * Real.exp (-(s * Y p))
  have hFi (s : ℝ) (hs : 0 ≤ s) : Integrable (F s) μ := by
    refine hA.norm.mono' (hA.aestronglyMeasurable.mul
      ((Real.continuous_exp.measurable.comp ((measurable_const.mul hY).neg)).aestronglyMeasurable)) ?_
    filter_upwards [hY₀] with p hp
    change ‖A p * Real.exp (-(s * Y p))‖ ≤ ‖A p‖
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hp)))
  have hdiff (p : Ω) : HasDerivAt (fun s => F s p)
      (-(A p * Y p * Real.exp (-(a * Y p)))) a := by
    have h := ((((hasDerivAt_id a).mul_const (Y p)).neg.exp).const_mul (A p))
    convert h using 1
    simp only [id_eq, Pi.neg_apply]
    ring
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun s => slope (fun u => F u p) a s) (𝓝[>] a)
      (𝓝 (-(A p * Y p * Real.exp (-(a * Y p))))) :=
    ae_of_all _ fun p =>
      (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi_self (a := a))).mp (hdiff p).hasDerivWithinAt
  have hbound : ∀ᶠ s in 𝓝[>] a, ∀ᵐ p ∂μ,
      ‖slope (fun u => F u p) a s‖ ≤ ‖A p * Y p‖ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : a < s)
    filter_upwards [hY₀] with p hp
    let d := (s - a) * Y p
    have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hs.le) hp
    have h₀ : 0 ≤ 1 - Real.exp (-d) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h₁ : 1 - Real.exp (-d) ≤ d := by linarith only [Real.add_one_le_exp (-d)]
    have hfactor : F s p - F a p = -(A p * Real.exp (-(a * Y p))) * (1 - Real.exp (-d)) := by
      dsimp [F, d]
      rw [show -(s * Y p) = -(a * Y p) + -((s - a) * Y p) by ring, Real.exp_add]
      ring
    rw [slope_def_field, hfactor, norm_div, norm_mul, norm_neg, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg h₀,
      Real.norm_of_nonneg (sub_nonneg.mpr hs.le), norm_mul, Real.norm_of_nonneg hp]
    apply (div_le_iff₀ (sub_pos.mpr hs)).2
    calc
      _ ≤ (‖A p‖ * 1) * d :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hp)))
          (norm_nonneg _)) h₁ h₀ (mul_nonneg (norm_nonneg _) zero_le_one)
      _ = _ := by dsimp [d]; ring
  have hmeas : ∀ᶠ s in 𝓝[>] a, AEStronglyMeasurable (fun p => slope (fun u => F u p) a s) μ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : a < s)
    simpa only [slope_def_field] using
      (((hFi s (ha.trans hs.le)).sub (hFi a ha)).div_const (s - a)).aestronglyMeasurable
  have ht := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hAY.norm hlim
  rw [integral_neg] at ht
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici a \ {a} = Ioi a by
    ext s
    simp [lt_iff_le_and_ne]]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : a < s)
  rw [slope_def_field, ← integral_sub (hFi s (ha.trans hs.le)) (hFi a ha), ← integral_div]
  simp only [slope_def_field]

/-- A bounded exponential tilt preserves integrability for
nonnegative strength and state. -/
theorem integrable_mul_laplace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A X : Ω → ℝ} (hA : Integrable A μ) (hX : Measurable X)
    (hX₀ : ∀ᵐ p ∂μ, 0 ≤ X p) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun p => A p * Real.exp (-(q * X p))) μ := by
  refine hA.norm.mono' (hA.aestronglyMeasurable.mul
    ((Real.continuous_exp.measurable.comp ((measurable_const.mul hX).neg)).aestronglyMeasurable)) ?_
  filter_upwards [hX₀] with p hp
  change ‖A p * Real.exp (-(q * X p))‖ ≤ ‖A p‖
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hq hp)))

/-- Exact first strength differentiation, valid even when the second
strength is zero. The logarithmic transform and its strength
derivative are deterministic inputs. -/
theorem one_point_laplace_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : ∀ᵐ p ∂μ, 0 ≤ X p) (hY₀ : ∀ᵐ p ∂μ, 0 ≤ Y p) (hXi : Integrable X μ)
    {U : ℝ → ℝ → ℝ} {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hLap : ∀ r ≥ a, (∫ p, Real.exp (-(r * X p + b * Y p)) ∂μ) =
      Real.exp (-U r b))
    (hD : HasDerivWithinAt (fun r => U r b) D (Ici a) a) :
    (∫ p, X p * Real.exp (-(a * X p + b * Y p)) ∂μ) = Real.exp (-U a b) * D := by
  let A := fun p => Real.exp (-(b * Y p))
  have hA : Integrable A μ := by
    have hi := integrable_mul_laplace (A := fun _ => (1 : ℝ)) (integrable_const _) hY hY₀ hb
    simpa only [one_mul] using hi
  have hAX : Integrable (fun p => A p * X p) μ := by
    simpa only [A, mul_comm] using integrable_mul_laplace hXi hY hY₀ hb
  have hleft := laplace_hasDerivWithinAt hA hX hX₀ hAX ha
  have he (r : ℝ) (hr : r ∈ Ici a) :
      (∫ p, A p * Real.exp (-(r * X p)) ∂μ) = Real.exp (-U r b) := by
    rw [← hLap r hr]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by dsimp [A]; rw [← Real.exp_add]; congr 1; ring
  have hr := hD.neg.exp
  have hsame : -(∫ p, A p * X p * Real.exp (-(a * X p)) ∂μ) =
      Real.exp (-U a b) * -D :=
    (uniqueDiffWithinAt_Ici a).eq_deriv _ (hleft.congr_of_mem (fun r hr => (he r hr).symm) (mem_Ici.mpr le_rfl)) hr
  have hint : (∫ p, A p * X p * Real.exp (-(a * X p)) ∂μ) =
      ∫ p, X p * Real.exp (-(a * X p + b * Y p)) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      dsimp [A]
      rw [show -(a * X p + b * Y p) = -(b * Y p) + -(a * X p) by ring, Real.exp_add]
      ring
  rw [hint] at hsame
  linarith only [hsame]

/-- Mixed differentiation at an arbitrary nonnegative strength
pair. In particular, using the right derivative at a zero second
strength gives the archive's mixed one-point insertion. -/
theorem mixed_laplace_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : ∀ᵐ p ∂μ, 0 ≤ X p) (hY₀ : ∀ᵐ p ∂μ, 0 ≤ Y p)
    (hXi : Integrable X μ) (hXY : Integrable (fun p => X p * Y p) μ)
    {U : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {a b E I : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hLap : ∀ r ≥ a, ∀ s ≥ b, (∫ p, Real.exp (-(r * X p + s * Y p)) ∂μ) =
      Real.exp (-U r s))
    (hD : ∀ s ≥ b, HasDerivWithinAt (fun r => U r s) (D s) (Ici a) a)
    (hE : HasDerivWithinAt (U a) E (Ici b) b)
    (hI : HasDerivWithinAt D (-I) (Ici b) b) :
    (∫ p, X p * Y p * Real.exp (-(a * X p + b * Y p)) ∂μ) =
      Real.exp (-U a b) * (D b * E + I) := by
  let A := fun p => X p * Real.exp (-(a * X p))
  have hA : Integrable A μ := integrable_mul_laplace hXi hX hX₀ ha
  have hAY : Integrable (fun p => A p * Y p) μ := by
    have hi := integrable_mul_laplace hXY hX hX₀ ha
    convert hi using 1
    ext p
    dsimp [A]
    ring
  have hl (s : ℝ) (hs : s ∈ Ici b) : (∫ p, A p * Real.exp (-(s * Y p)) ∂μ) =
      Real.exp (-U a s) * D s := by
    rw [← one_point_laplace_moment hX hY hX₀ hY₀ hXi ha (hb.trans hs)
      (fun r hr => hLap r hr s hs) (hD s hs)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      dsimp [A]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have hleft := laplace_hasDerivWithinAt hA hY hY₀ hAY hb
  have hright := hE.neg.exp.mul hI
  have hsame := (uniqueDiffWithinAt_Ici b).eq_deriv _
    (hleft.congr_of_mem (fun s hs => (hl s hs).symm) (mem_Ici.mpr le_rfl)) hright
  have hint : (∫ p, A p * Y p * Real.exp (-(b * Y p)) ∂μ) =
      ∫ p, X p * Y p * Real.exp (-(a * X p + b * Y p)) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      dsimp [A]
      rw [show -(a * X p + b * Y p) = -(a * X p) + -(b * Y p) by ring, Real.exp_add]
      ring
  rw [hint, Pi.neg_apply] at hsame
  have he := congrArg Neg.neg hsame
  rw [neg_neg] at he
  exact he.trans (by ring)

/-- A signed Laplace identity with an integrable lower strength
justifies the exponential-screen insertion. A strictly smaller strength
dominates the differentiated integrand, even for an unbounded screen.
The logarithmic transform V is parameterized by the increment at q. -/
theorem signed_laplace_screen_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X W : Ω → ℝ} (hX : Measurable X) (hW : Measurable W)
    (hX₀ : ∀ᵐ p ∂μ, 0 ≤ X p) {q₀ q v₀ D : ℝ} (hq : q₀ < q)
    {V : ℝ → ℝ}
    (hbase : (∫ p, Real.exp (W p - q₀ * X p) ∂μ) = Real.exp (-v₀))
    (hLap : ∀ r ≥ 0, (∫ p, Real.exp (W p - (q + r) * X p) ∂μ) =
      Real.exp (-V r))
    (hD : HasDerivWithinAt V D (Ici 0) 0) :
    Integrable (fun p => X p * Real.exp (W p - q * X p)) μ ∧
      (∫ p, X p * Real.exp (W p - q * X p) ∂μ) = Real.exp (-V 0) * D := by
  let A₀ := fun p => Real.exp (W p - q₀ * X p)
  let A := fun p => Real.exp (W p - q * X p)
  let d := q - q₀
  have hd : 0 < d := sub_pos.mpr hq
  have hA₀ : Integrable A₀ μ := by
    by_contra hn
    exact (Real.exp_pos (-v₀)).ne' (hbase.symm.trans (integral_undef hn))
  have hAm : Measurable A :=
    Real.continuous_exp.measurable.comp (hW.sub (measurable_const.mul hX))
  have hA : Integrable A μ := by
    refine hA₀.mono' hAm.aestronglyMeasurable ?_
    filter_upwards [hX₀] with p hp
    rw [Real.norm_of_nonneg (show 0 ≤ A p from (Real.exp_pos _).le)]
    exact Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right hq.le hp) _)
  have hAX : Integrable (fun p => A p * X p) μ := by
    refine (hA₀.div_const d).mono' (hAm.mul hX).aestronglyMeasurable ?_
    filter_upwards [hX₀] with p hp
    have he : d * X p ≤ Real.exp (d * X p) := by linarith [Real.add_one_le_exp (d * X p)]
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ A p from (Real.exp_pos _).le) hp)]
    apply (le_div_iff₀ hd).2
    calc
      _ = A p * (d * X p) := by ring
      _ ≤ A p * Real.exp (d * X p) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = A₀ p := by
        dsimp [A, A₀, d]
        rw [← Real.exp_add]
        congr 1
        ring
  have hl := laplace_hasDerivWithinAt hA hX hX₀ hAX (a := 0) le_rfl
  have he (r : ℝ) (hr : r ∈ Ici 0) : (∫ p, A p * Real.exp (-(r * X p)) ∂μ) =
      Real.exp (-V r) := by
    rw [← hLap r hr]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      dsimp [A]
      rw [← Real.exp_add]
      congr 1
      ring
  have hsame := (uniqueDiffWithinAt_Ici 0).eq_deriv _
    (hl.congr_of_mem (fun r hr => (he r hr).symm) (mem_Ici.mpr le_rfl)) hD.neg.exp
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hsame
  refine ⟨?_, ?_⟩
  · simpa only [A, mul_comm] using hAX
  · simp only [A, mul_comm (Real.exp _) (X _), Pi.neg_apply] at hsame
    linarith only [hsame]

/-- The point-source strength normalization cancels the spectral
power of the small macrobox. -/
theorem strength_scale_mul {m ell : ℝ} (hm : 0 < m) :
    (m ^ (-(1 / 2 : ℝ))) ^ (2 * ell) * m ^ ell = 1 := by
  rw [← Real.rpow_mul hm.le, show -(1 / 2 : ℝ) * (2 * ell) = -ell by ring,
    Real.rpow_neg hm.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hm _).ne']

/-- Integrate the near-diagonal lower bounds over the archived
space-time box. Here K is the terminal pairing of the killed
propagator with the initial profile. D and E are the two strength
derivatives evaluated at the intermediate time and location. -/
theorem mixed_macrobox_integral_lower {m ell cD cE cK t : ℝ} (hm : 0 < m)
    (ht : 2 * m ≤ t) (hD₀ : 0 ≤ cD) (hE₀ : 0 ≤ cE) (hK₀ : 0 ≤ cK)
    (D E K : ℝ × ℝ → ℝ)
    (hi : IntegrableOn (fun p => K p * D p * E p) (Ioc 0 t ×ˢ (univ : Set ℝ))
      ((volume : Measure ℝ).prod volume))
    (hn : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Ioc 0 t ×ˢ (univ : Set ℝ)),
      0 ≤ K p * D p * E p)
    (hD : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m),
      cD / Real.sqrt m ≤ D p)
    (hE : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m),
      cE / Real.sqrt m ≤ E p)
    (hK : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m),
      cK * m ^ ell ≤ K p) :
    2 * cK * cD * cE * (Real.sqrt m * m ^ ell) ≤
      ∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), K p * D p * E p ∂((volume : Measure ℝ).prod volume) := by
  let A := Icc m (2 * m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m)
  let B := Ioc 0 t ×ˢ (univ : Set ℝ)
  let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let c := (cK * m ^ ell) * (cD / Real.sqrt m) * (cE / Real.sqrt m)
  have hsub : A ⊆ B := by
    intro p hp
    exact ⟨⟨hm.trans_le hp.1.1, hp.1.2.trans ht⟩, mem_univ _⟩
  have hA : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
  have hvol : ν A = ENNReal.ofReal (m * (2 * Real.sqrt m)) := by
    dsimp [ν, A]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hfinite : ν A < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have hpoint (p : ℝ × ℝ) (hp : p ∈ A) : c ≤ K p * D p * E p := by
    have hS : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    have hKn := (mul_nonneg hK₀ (Real.rpow_nonneg hm.le ell)).trans (hK p hp)
    have hDn := (div_nonneg hD₀ hS.le).trans (hD p hp)
    exact mul_le_mul (mul_le_mul (hK p hp) (hD p hp) (div_nonneg hD₀ hS.le) hKn)
      (hE p hp) (div_nonneg hE₀ hS.le) (mul_nonneg hKn hDn)
  calc
    _ = ∫ _p in A, c ∂ν := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol,
        ENNReal.toReal_ofReal (by positivity)]
      dsimp [c]
      field_simp [(Real.sqrt_pos.mpr hm).ne']
      rw [Real.sq_sqrt hm.le]
    _ ≤ ∫ p in A, K p * D p * E p ∂ν :=
      setIntegral_mono_on (integrableOn_const hfinite.ne) (hi.mono_set hsub) hA hpoint
    _ ≤ _ := setIntegral_mono_set hi hn hsub.eventuallyLE

/-- The exact mixed transform and the small-box kernel inputs imply
the archived lower bound with explicit constants. For the intended
application X and Y are the two field evaluations. The integral
which represents the negative mixed logarithmic derivative is the
only killed-propagator identity needed here. -/
theorem mixed_one_point_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX₀ : ∀ᵐ p ∂μ, 0 ≤ X p) (hY₀ : ∀ᵐ p ∂μ, 0 ≤ Y p)
    (hXi : Integrable X μ) (hXY : Integrable (fun p => X p * Y p) μ)
    {m ell t C cD cE cK : ℝ} (hm : 0 < m) (ht : 2 * m ≤ t)
    (hcD : 0 ≤ cD) (hcE : 0 ≤ cE) (hcK : 0 ≤ cK)
    {U : ℝ → ℝ → ℝ} {Dx : ℝ → ℝ} {Ey : ℝ}
    (hLap : ∀ r ≥ m ^ (-(1 / 2 : ℝ)), ∀ s ≥ 0,
      (∫ p, Real.exp (-(r * X p + s * Y p)) ∂μ) = Real.exp (-U r s))
    (hDx : ∀ s ≥ 0, HasDerivWithinAt (fun r => U r s) (Dx s)
      (Ici (m ^ (-(1 / 2 : ℝ)))) (m ^ (-(1 / 2 : ℝ))))
    (hEy : HasDerivWithinAt (U (m ^ (-(1 / 2 : ℝ)))) Ey (Ici 0) 0)
    (hDx₀ : 0 ≤ Dx 0) (hEy₀ : 0 ≤ Ey) (hU : U (m ^ (-(1 / 2 : ℝ))) 0 ≤ C)
    (D E K : ℝ × ℝ → ℝ)
    (hDeriv : HasDerivWithinAt Dx
      (-(∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), K p * D p * E p ∂((volume : Measure ℝ).prod volume)))
      (Ici 0) 0)
    (hi : IntegrableOn (fun p => K p * D p * E p) (Ioc 0 t ×ˢ (univ : Set ℝ))
      ((volume : Measure ℝ).prod volume))
    (hn : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Ioc 0 t ×ˢ (univ : Set ℝ)),
      0 ≤ K p * D p * E p)
    (hD : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m), cD / Real.sqrt m ≤ D p)
    (hE : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m), cE / Real.sqrt m ≤ E p)
    (hK : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (-Real.sqrt m) (Real.sqrt m), cK * m ^ ell ≤ K p) :
    (2 * cK * cD * cE * Real.exp (-C)) * Real.sqrt m ≤
      (m ^ (-(1 / 2 : ℝ))) ^ (2 * ell) *
        ∫ p, X p * Y p * Real.exp (-(m ^ (-(1 / 2 : ℝ)) * X p)) ∂μ := by
  let q := m ^ (-(1 / 2 : ℝ))
  have hq : 0 ≤ q := Real.rpow_nonneg hm.le _
  have hl := mixed_laplace_moment hX hY hX₀ hY₀ hXi hXY hq le_rfl hLap hDx hEy hDeriv
  simp only [zero_mul, add_zero] at hl
  rw [hl]
  have hbox := mixed_macrobox_integral_lower hm ht hcD hcE hcK D E K hi hn hD hE hK
  have hbox₀ : 0 ≤ 2 * cK * cD * cE * (Real.sqrt m * m ^ ell) := by positivity
  have hem := Real.exp_le_exp.mpr (neg_le_neg hU)
  have hscale : q ^ (2 * ell) * m ^ ell = 1 := strength_scale_mul hm
  calc
    _ = q ^ (2 * ell) * (Real.exp (-C) *
        (2 * cK * cD * cE * (Real.sqrt m * m ^ ell))) := by
      rw [show q ^ (2 * ell) * (Real.exp (-C) *
        (2 * cK * cD * cE * (Real.sqrt m * m ^ ell))) =
        (q ^ (2 * ell) * m ^ ell) * ((2 * cK * cD * cE * Real.exp (-C)) * Real.sqrt m) by ring,
        hscale, one_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq _)
      exact mul_le_mul hem (hbox.trans (le_add_of_nonneg_left (mul_nonneg hDx₀ hEy₀)))
        hbox₀ (Real.exp_pos _).le

end SBM.SelectionLaplaceMoments
