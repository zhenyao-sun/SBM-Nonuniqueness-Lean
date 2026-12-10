import SBM.SelectionLatticeDuhamel
import SBM.WalshFubini
import SBM.PredictableConvolution
import SBM.WalshConvolutionContinuity

namespace SBM.SelectionLatticeWalshDuhamel

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SBM.SelectionLatticeDuhamel SBM.SelectionLatticeMildKernel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

private noncomputable def argAdd (g k : PredictableL2 F) : PredictableL2 F :=
  ⟨g.val + k.val, g.predictable.add k.predictable, g.squareIntegrable.add k.squareIntegrable⟩

private noncomputable def argSub (g k : PredictableL2 F) : PredictableL2 F :=
  ⟨g.val - k.val, g.predictable.sub k.predictable, g.squareIntegrable.sub k.squareIntegrable⟩

private noncomputable def argScale (a : ℝ) (g : PredictableL2 F) : PredictableL2 F :=
  ⟨fun z => a * g.val z, g.predictable.const_mul a, g.squareIntegrable.const_mul a⟩

private theorem domain_add (W : WhiteNoise F) (g k : PredictableL2 F) :
    W.walshDomainElement (argAdd g k) = W.walshDomainElement g + W.walshDomainElement k :=
  Subtype.ext (MemLp.toLp_add g.squareIntegrable k.squareIntegrable)

private theorem domain_sub (W : WhiteNoise F) (g k : PredictableL2 F) :
    W.walshDomainElement (argSub g k) = W.walshDomainElement g - W.walshDomainElement k :=
  Subtype.ext (MemLp.toLp_sub g.squareIntegrable k.squareIntegrable)

private theorem domain_scale (W : WhiteNoise F) (a : ℝ) (g : PredictableL2 F) :
    W.walshDomainElement (argScale a g) = a • W.walshDomainElement g :=
  Subtype.ext (MemLp.toLp_const_smul a g.squareIntegrable)

private noncomputable def argDrift (h : ℝ) (G : ℤ → PredictableL2 F) (i : ℤ) : PredictableL2 F :=
  argScale (2 * h ^ 2)⁻¹ (argSub (argAdd (G (i + 1)) (G (i - 1))) (argScale 2 (G i)))

private theorem domain_drift (W : WhiteNoise F) (h : ℝ) (G : ℤ → PredictableL2 F) (i : ℤ) :
    W.walshDomainElement (argDrift h G i) =
      neighborDrift h (fun j => W.walshDomainElement (G j)) i := by
  rw [argDrift, domain_scale, domain_sub, domain_add, domain_scale, neighborDrift]

private theorem walsh_drift (W : WhiteNoise F) (h : ℝ) (G : ℤ → PredictableL2 F) (i : ℤ) :
    W.walshIntegral.integral (argDrift h G i) =
      neighborDrift h (fun j => W.walshIntegral.integral (G j)) i := by
  simp only [← W.walshLinearIsometry_domainElement, domain_drift, neighborDrift, map_smul, map_sub,
    map_add]

private theorem walsh_sub (W : WhiteNoise F) (g k : PredictableL2 F) :
    W.walshIntegral.integral (argSub g k) =
      W.walshIntegral.integral g - W.walshIntegral.integral k := by
  simp only [← W.walshLinearIsometry_domainElement, domain_sub, map_sub]

omit [IsProbabilityMeasure P] in
private theorem argDrift_val (h r : ℝ) (i : ℤ) (c : Ω × SpaceTime → ℝ)
    (G : ℤ → ℝ → PredictableL2 F) (hG : ∀ j s z, (G j s).val z = dampedRow h 0 s j z.2 * c z)
    (z : Ω × SpaceTime) :
    (argDrift h (fun j => G j r) i).val z =
      neighborDrift h (fun j => dampedRow h 0 r j z.2) i * c z := by
  change (2 * h ^ 2)⁻¹ * (((G (i + 1) r).val z + (G (i - 1) r).val z) - 2 * (G i r).val z) = _
  rw [hG, hG, hG, neighborDrift_real]
  ring

set_option maxHeartbeats 500000 in
/-- Exact stochastic Duhamel identity. The cell-local Walsh term is the initial
term of the causal row. The remaining Poisson smoothing is the time integral
of the nearest-neighbor drift of the stochastic convolution, in (L^2(P)). -/
theorem walsh_duhamel (W : WhiteNoise F) {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c)
    (G : ℤ → ℝ → PredictableL2 F) (hG : ∀ j r z, (G j r).val z = dampedRow h 0 r j z.2 * c z)
    (hGi : ∀ j, IntegrableOn (fun r => W.walshDomainElement (G j r)) (Ioc 0 t))
    (k : PredictableL2 F) (hk : ∀ z, k.val z = localRow h t i z.2 * c z) :
    W.walshIntegral.integral (G i t) = W.walshIntegral.integral k +
      ∫ r in Ioc 0 t, neighborDrift h (fun j => W.walshIntegral.integral (G j r)) i := by
  let H (r : ℝ) := argDrift h (fun j => G j r) i
  have hHi : IntegrableOn (fun r => W.walshDomainElement (H r)) (Ioc 0 t) := by
    let V (j : ℤ) (r : ℝ) := W.walshDomainElement (G j r)
    have hi : IntegrableOn (fun r => (2 * h ^ 2)⁻¹ • ((V (i + 1) r + V (i - 1) r) -
        (2 : ℝ) • V i r)) (Ioc 0 t) := by
      exact (((hGi (i + 1)).add (hGi (i - 1))).sub ((hGi i).fun_smul (2 : ℝ))).fun_smul _
    exact hi.congr (Eventually.of_forall fun r =>
      (domain_drift W h (fun j => G j r) i).symm)
  let D (q : ℝ × (Ω × SpaceTime)) :=
    neighborDrift h (fun j => dampedRow h 0 q.1 j q.2.2) i * c q.2
  have hr (j : ℤ) : Measurable (fun q : ℝ × (Ω × SpaceTime) => dampedRow h 0 q.1 j q.2.2) :=
    (measurable_dampedRow hh 0 j).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hm : Measurable D := by
    unfold D
    simp only [neighborDrift_real]
    exact ((((hr _).add (hr _)).sub ((hr _).const_mul 2)).div_const _).mul
      (hc.comp measurable_snd)
  let g := argSub (G i t) k
  have heq : g.val = fun z => ∫ r in Ioc 0 t, D (r, z) := by
    funext z
    change (G i t).val z - k.val z = _
    rw [hG, hk, ← sub_mul]
    simp only [D]
    rw [integral_mul_const, dampedRow_zero_duhamel h t i z.2, add_sub_cancel_left]
  have Hf := W.walshIntegral_parameter_integral H hHi D hm.aestronglyMeasurable
    (Eventually.of_forall fun r => Eventually.of_forall fun z => argDrift_val h r i c G hG z) g heq
  simp only [g, H, walsh_sub, walsh_drift] at Hf
  exact eq_add_of_sub_eq' Hf

private theorem undampedRow_integrable {h : ℝ} (hh : 0 < h) (r : ℝ) (j : ℤ) :
    Integrable (dampedRow h 0 r j) intensity := by
  by_cases hr : 0 ≤ r
  · exact (undampedRow_mass hh hr j).1
  · have he : dampedRow h 0 r j = 0 := by
      funext z
      exact if_neg fun H : 0 < z.1 ∧ z.1 < r => hr (H.1.trans H.2).le
    rw [he]
    exact integrable_zero _ _ _

private theorem undampedRow_sq_integrable {h : ℝ} (hh : 0 < h) (r : ℝ) (j : ℤ) :
    Integrable (fun z => dampedRow h 0 r j z ^ 2) intensity := by
  refine ((undampedRow_integrable hh r j).const_mul h⁻¹).mono'
    ((measurable_dampedRow_at hh 0 r j).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  change ‖dampedRow h 0 r j z ^ 2‖ ≤ h⁻¹ * dampedRow h 0 r j z
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (dampedRow_le hh le_rfl r j z) (dampedRow_nonneg hh _ _ _ _)

private theorem undampedRow_sq_diff_integrable {h : ℝ} (hh : 0 < h) (r t : ℝ) (j : ℤ) :
    Integrable (fun z => (dampedRow h 0 r j z - dampedRow h 0 t j z) ^ 2) intensity := by
  let d := fun z => dampedRow h 0 r j z - dampedRow h 0 t j z
  have hd : Integrable d intensity := (undampedRow_integrable hh r j).sub (undampedRow_integrable hh t j)
  have hm := (measurable_dampedRow_at hh 0 r j).sub (measurable_dampedRow_at hh 0 t j)
  refine (hd.abs.const_mul (2 * h⁻¹)).mono' (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  change ‖(d z) ^ 2‖ ≤ 2 * h⁻¹ * |d z|
  have ha : |d z| ≤ 2 * h⁻¹ := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (dampedRow_nonneg hh _ _ _ _), abs_of_nonneg (dampedRow_nonneg hh _ _ _ _)]
    linarith [dampedRow_le hh le_rfl r j z, dampedRow_le hh le_rfl t j z])
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

private theorem tendsto_undampedRow_sq_diff {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℤ) :
    Tendsto (fun r => ∫ z, (dampedRow h 0 r i z - dampedRow h 0 t i z) ^ 2 ∂intensity) (𝓝 t) (𝓝 0) := by
  have H := (tendsto_dampedRow_abs_diff hh le_rfl t i).const_mul (2 * h⁻¹)
  simp only [mul_zero] at H
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ H
  intro r
  rw [← integral_const_mul]
  have hi := (((undampedRow_integrable hh r i).sub (undampedRow_integrable hh t i)).abs).const_mul
    (2 * h⁻¹)
  apply integral_mono (undampedRow_sq_diff_integrable hh r t i) hi
  intro z
  let d := dampedRow h 0 r i z - dampedRow h 0 t i z
  change d ^ 2 ≤ 2 * h⁻¹ * |d|
  have ha : |d| ≤ 2 * h⁻¹ := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (dampedRow_nonneg hh _ _ _ _), abs_of_nonneg (dampedRow_nonneg hh _ _ _ _)]
    linarith [dampedRow_le hh le_rfl r i z, dampedRow_le hh le_rfl t i z])
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- A uniformly square-integrable coefficient field gives continuous terminal
Poisson convolution classes in Walsh's closed domain. This provides the
Bochner integrability required by stochastic Duhamel on any finite window. -/
theorem continuous_poissonWalshDomain (W : WhiteNoise F) {h : ℝ} (hh : 0 < h) (i : ℤ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c)
    {M : ℝ} (_hM : 0 ≤ M) (hi : ∀ z, Integrable (fun ω => c (ω, z) ^ 2) P)
    (hb : ∀ z, (∫ ω, c (ω, z) ^ 2 ∂P) ≤ M)
    (G : ℝ → PredictableL2 F) (hG : ∀ r z, (G r).val z = dampedRow h 0 r i z.2 * c z) :
    Continuous (fun r => W.walshDomainElement (G r)) := by
  apply W.walshLinearIsometry.isometry.comp_continuous_iff.mp
  change Continuous (fun r => W.walshLinearIsometry (W.walshDomainElement (G r)))
  simp only [W.walshLinearIsometry_domainElement]
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let b (r : ℝ) := M * ∫ z, (dampedRow h 0 r i z - dampedRow h 0 t i z) ^ 2 ∂intensity
  have H : Tendsto b (𝓝 t) (𝓝 0) := by
    simpa only [b, mul_zero] using (tendsto_undampedRow_sq_diff hh t i).const_mul M
  have H' : Tendsto (fun r => Real.sqrt (b r)) (𝓝 t) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp H
  apply squeeze_zero (fun _ => dist_nonneg) _ H'
  intro r
  apply Real.le_sqrt_of_sq_le
  rw [dist_sq_L2_eq_integral, W.integral_sq_sub_walshIntegral]
  let w (z : SpaceTime) := (dampedRow h 0 r i z - dampedRow h 0 t i z) ^ 2
  have he (z : Ω × SpaceTime) : ((G r).val z - (G t).val z) ^ 2 = w z.2 * c z ^ 2 := by
    rw [hG r z, hG t z, ← sub_mul, mul_pow]
  simp_rw [he]
  have hw : Measurable w := ((measurable_dampedRow_at hh 0 r i).sub
    (measurable_dampedRow_at hh 0 t i)).pow_const 2
  exact (integral_noise_weight_mul_le w hw (fun _ => sq_nonneg _)
    (undampedRow_sq_diff_integrable hh r t i) _ (hc.pow_const 2) (fun _ => sq_nonneg _) hi hb).2

/-- The stochastic coordinate identity with concrete pointwise second-moment
inputs, without a separate Bochner hypothesis. -/
theorem poissonWalsh_duhamel (W : WhiteNoise F) {h : ℝ} (hh : 0 < h) (t : ℝ)
    (i : ℤ) (c : Ω × SpaceTime → ℝ) (hc : Measurable c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ z, Integrable (fun ω => c (ω, z) ^ 2) P)
    (hb : ∀ z, (∫ ω, c (ω, z) ^ 2 ∂P) ≤ M)
    (G : ℤ → ℝ → PredictableL2 F) (hG : ∀ j r z, (G j r).val z = dampedRow h 0 r j z.2 * c z)
    (k : PredictableL2 F) (hk : ∀ z, k.val z = localRow h t i z.2 * c z) :
    W.walshIntegral.integral (G i t) = W.walshIntegral.integral k +
      ∫ r in Ioc 0 t, neighborDrift h (fun j => W.walshIntegral.integral (G j r)) i := by
  apply walsh_duhamel W hh t i c hc G hG _ k hk
  intro j
  exact (continuous_poissonWalshDomain W hh j c hc hM hi hb (G j) (hG j)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

omit [IsProbabilityMeasure P] in
private theorem causalWeight_predictable (w : SpaceTime → ℝ) (hw : Measurable w)
    (hzero : ∀ z, z.1 ≤ 0 → w z = 0) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => w z.2) := by
  intro B hB
  classical
  let S : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ (univ : Set SpaceTime)}
  have he : (fun z : Ω × SpaceTime => w z.2) ⁻¹' B =
      {z | 0 < z.2.1 ∧ z.2 ∈ w ⁻¹' B} ∪ (if (0 : ℝ) ∈ B then Sᶜ else ∅) := by
    ext z
    by_cases hz : 0 < z.2.1
    · by_cases hB' : (0 : ℝ) ∈ B <;> simp [S, hz, hB']
    · by_cases hB' : (0 : ℝ) ∈ B <;> simp [S, hz, hB', hzero z.2 (le_of_not_gt hz)]
  rw [he]
  refine @MeasurableSet.union _ F.predictable _ _ (F.predictable_spaceTime (hw hB)) ?_
  split_ifs
  · exact (F.predictable_spaceTime MeasurableSet.univ).compl
  · exact @MeasurableSet.empty _ F.predictable

private noncomputable def argOfWeight (w : SpaceTime → ℝ) (hw : Measurable w)
    (hzero : ∀ z, z.1 ≤ 0 → w z = 0) (hwi : Integrable (fun z => w z ^ 2) intensity)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ z, Integrable (fun ω => c (ω, z) ^ 2) P)
    (hb : ∀ z, (∫ ω, c (ω, z) ^ 2 ∂P) ≤ M) : PredictableL2 F := by
  have hm := (causalWeight_predictable (F := F) w hw hzero).mul hc
  refine ⟨fun z => w z.2 * c z, hm, ?_⟩
  apply (memLp_two_iff_integrable_sq (hm.mono F.predictable_le le_rfl).aestronglyMeasurable).2
  simp only [mul_pow]
  exact (integral_noise_weight_mul_le _ (hw.pow_const 2) (fun _ => sq_nonneg _) hwi _
    ((hc.mono F.predictable_le le_rfl).pow_const 2) (fun _ => sq_nonneg _) hi hb).1

/-- Poisson stochastic convolution integrand with a uniform pointwise second-moment envelope. -/
noncomputable def poissonArg {h : ℝ} (hh : 0 < h) (r : ℝ) (i : ℤ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ z, Integrable (fun ω => c (ω, z) ^ 2) P)
    (hb : ∀ z, (∫ ω, c (ω, z) ^ 2 ∂P) ≤ M) : PredictableL2 F :=
  argOfWeight _ (measurable_dampedRow_at hh 0 r i)
    (fun z hz => if_neg fun H : 0 < z.1 ∧ z.1 < r => hz.not_gt H.1)
    (undampedRow_sq_integrable hh r i) c hc hi hb

theorem poissonArg_val {h : ℝ} (hh : 0 < h) (r : ℝ) (i : ℤ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ z, Integrable (fun ω => c (ω, z) ^ 2) P)
    (hb : ∀ z, (∫ ω, c (ω, z) ^ 2 ∂P) ≤ M) (z : Ω × SpaceTime) :
    (poissonArg hh r i c hc hi hb).val z = dampedRow h 0 r i z.2 * c z := rfl

/-- The cell-local Walsh integrand with the lattice drift normalization. -/
noncomputable def localArg {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ z, Integrable (fun ω => c (ω, z) ^ 2) P)
    (hb : ∀ z, (∫ ω, c (ω, z) ^ 2 ∂P) ≤ M) : PredictableL2 F :=
  argOfWeight _ (measurable_localRow hh t i)
    (fun z hz => if_neg fun H : 0 < z.1 ∧ z.1 < t => hz.not_gt H.1)
    (integrable_localRow_sq hh ht i) c hc hi hb

theorem localArg_val {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hi : ∀ z, Integrable (fun ω => c (ω, z) ^ 2) P)
    (hb : ∀ z, (∫ ω, c (ω, z) ^ 2 ∂P) ≤ M) (z : Ω × SpaceTime) :
    (localArg hh ht i c hc hi hb).val z = localRow h t i z.2 * c z := rfl

/-- Stochastic Duhamel for the canonical admissible Poisson and local arguments. -/
theorem poissonArg_duhamel (W : WhiteNoise F) {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ z, Integrable (fun ω => c (ω, z) ^ 2) P)
    (hb : ∀ z, (∫ ω, c (ω, z) ^ 2 ∂P) ≤ M) :
    W.walshIntegral.integral (poissonArg hh t i c hc hi hb) =
      W.walshIntegral.integral (localArg hh ht i c hc hi hb) +
      ∫ r in Ioc 0 t, neighborDrift h (fun j =>
        W.walshIntegral.integral (poissonArg hh r j c hc hi hb)) i := by
  exact poissonWalsh_duhamel W hh t i c (hc.mono F.predictable_le le_rfl) hM hi hb
    (fun j r => poissonArg hh r j c hc hi hb) (fun _ _ _ => rfl) _ (fun _ => rfl)

end SBM.SelectionLatticeWalshDuhamel
