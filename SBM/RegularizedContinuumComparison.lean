import SBM.RegularizedLatticeStability

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace SBM

open SelectionLatticeMild SelectionLatticeCoordinate SelectionLatticeWalshCells
open SelectionWalshKernelStability

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The regularized mild equation on a fixed horizon with an explicit
predictable additive forcing. -/
structure PrescribedRegularizedMildOn (W : WhiteNoise F) (η T : ℝ)
    (f : ℝ → ℝ) (b u : Field Ω) : Prop where
  predictable : Measurable[F.predictable] (fun p : Ω × SpaceTime => u p.1 p.2.1 p.2.2)
  initial : ∀ x, ∀ᵐ ω ∂P, u ω 0 x = f x
  moments : ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x,
    Integrable (fun ω => u ω t x ^ 2) P ∧ (∫ ω, u ω t x ^ 2 ∂P) ≤ B
  mild : ∀ t ∈ Ioc 0 T, ∀ x, ∃ g : PredictableL2 F,
    g.val = regularizedConvolutionIntegrand η u t x ∧
    ∀ᵐ ω ∂P, u ω t x = heatFlow f t x + W.walshIntegral.integral g ω +
      driftConvolution b ω t x

set_option maxHeartbeats 550000 in
/-- The cell-extended fields converge in measure at every observation
when sampled on a common fine mesh with the stated initial error. -/
theorem PrescribedRegularizedMildOn.lattice_tendstoInMeasure
    {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {f : ℝ → ℝ} {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b v : Field Ω} (hV : PrescribedRegularizedMildOn W η T f b v)
    (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    {Bb : ℝ} (hBb₀ : 0 ≤ Bb) (hBb : ∀ ω r y, |b ω r y| ≤ Bb)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hhlim : Tendsto h atTop (𝓝[>] 0))
    {u : ℕ → Field Ω} (hU : ∀ n,
      IsLatticeMild W (h n) (regularizedCoeff η) (fun j => f (h n * (j : ℝ))) b (u n))
    {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 6 * (2 * Real.sqrt η)⁻¹ ^ 2 * ρ < 1)
    (hGain : ∀ n (t : Icc (0 : ℝ) T) x,
      Integrable (weightedRow a t (centeredRow (h n) t x)) intensity ∧
      (∫ z, weightedRow a t (centeredRow (h n) t x) z ∂intensity) ≤ ρ)
    {εI : ℕ → ℝ} (hεI : Tendsto εI atTop (𝓝 0))
    (hInitial : ∀ n (t : Icc (0 : ℝ) T) x,
      |initialFlow (h n) (fun j => f (h n * (j : ℝ))) t (cellIndex (h n) x) -
        heatFlow f t x| ≤ εI n) (t : Icc (0 : ℝ) T) (x : ℝ) :
    TendstoInMeasure P (fun n ω => u n ω t x) atTop (fun ω => v ω t x) := by
  obtain ⟨B, hB₀, hB⟩ := hV.moments
  obtain ⟨εK, hεK₀, hεK, hK⟩ := exists_centeredRow_sq_error hT
  obtain ⟨εS, _, hεS, hS⟩ := exists_cell_sourceFlow_error (Ω := Ω) T
  have hSourceMeas (ω : Ω) : Measurable (fun p : SpaceTime => b ω p.1 p.2) :=
    (hb.mono F.predictable_le le_rfl).comp (measurable_const.prodMk measurable_id)
  have hInitialLim : Tendsto (fun n => εI n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hεI.pow 2
  have hSourceLim : Tendsto (fun n => (Bb * εS (h n)) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hεS.comp hhlim).const_mul Bb).pow 2
  let V := W.continuumKernelMild f b v hV.initial hV.mild
  let U (n : ℕ) := (hU n).kernelMild (T := T) (hh n) (fun _ => hBf _)
  have hInputs (n : ℕ) : ComparisonInputs (U n) V a ρ (εK (h n))
      (εI n ^ 2) ((Bb * εS (h n)) ^ 2) (1 + B) :=
    lattice_comparisonInputs_of_errors hη.le (hh n) hT hBf (hU n) hb hV.predictable
      hV.initial hV.mild ha hB (hGain n)
      (fun t x => hK (h n) (hh n) t t.property x)
      (hInitial n) (fun t x ω => hS (h n) (hh n) t t.property x b ω (hSourceMeas ω) Bb hBb₀ (hBb ω))
  exact (convergence_of_kernel_errors hη hT V U ha (add_nonneg zero_le_one hB₀)
    hρ (fun n => hεK₀ (h n)) (hεK.comp hhlim) hInitialLim hSourceLim hInputs t x).2

/-- Every deterministic observation preserves order under convergence in
measure of ordered pairs on the same probability space. -/
private theorem ae_le_of_tendstoInMeasure_pair {α : Type} [MeasurableSpace α] {μ : Measure α}
    {u v : ℕ → α → ℝ} {U V : α → ℝ} (hu : TendstoInMeasure μ u atTop U)
    (hv : TendstoInMeasure μ v atTop V) (hO : ∀ n, v n ≤ᵐ[μ] u n) :
    V ≤ᵐ[μ] U := by
  obtain ⟨a, ha, hU⟩ := hu.exists_seq_tendsto_ae
  obtain ⟨b, hb, hV⟩ := (hv.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hU, hV, ae_all_iff.mpr hO] with x hu hv ho
  exact le_of_tendsto_of_tendsto' hv (hu.comp hb.tendsto_atTop) (fun n => ho (a (b n)))

set_option maxHeartbeats 650000 in
/-- Actual same-noise continuum comparison for bounded Lipschitz initial
data and ordered bounded predictable additive sources. -/
theorem PrescribedRegularizedMildOn.compare_bounded_sources
    {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {f g : ℝ → ℝ} {Cf Cg : ℝ≥0} (hf : LipschitzWith Cf f) (hg : LipschitzWith Cg g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg) (hfg : ∀ x, g x ≤ f x)
    {b c u v : Field Ω}
    (hU : PrescribedRegularizedMildOn W η T f b u)
    (hV : PrescribedRegularizedMildOn W η T g c v)
    (hb : Measurable[F.predictable] (fun p : Ω × SpaceTime => b p.1 p.2.1 p.2.2))
    (hc : Measurable[F.predictable] (fun p : Ω × SpaceTime => c p.1 p.2.1 p.2.2))
    {Bb Bc : ℝ} (hBb₀ : 0 ≤ Bb) (hBc₀ : 0 ≤ Bc)
    (hBb : ∀ ω r x, |b ω r x| ≤ Bb) (hBc : ∀ ω r x, |c ω r x| ≤ Bc)
    (hbc : ∀ ω r x, c ω r x ≤ b ω r x) :
    ∀ t ∈ Icc 0 T, ∀ x, (fun ω => v ω t x) ≤ᵐ[P] fun ω => u ω t x := by
  classical
  let L := (2 * Real.sqrt η)⁻¹ ^ 2
  have hL : 0 < L := by unfold L; positivity
  let ρ := (12 * L)⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hSmall : 6 * (2 * Real.sqrt η)⁻¹ ^ 2 * ρ < 1 := by
    change 6 * L * (12 * L)⁻¹ < 1
    have he : 6 * L * (12 * L)⁻¹ = 1 / 2 := by field_simp [hL.ne']; norm_num
    rw [he]
    norm_num
  obtain ⟨a, ha, hGain⟩ := exists_eventually_centeredRow_gain hT.le hρ
  let q (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hq (n : ℕ) : 0 < q n := by unfold q; positivity
  have hqLim : Tendsto q atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hSelect (n : ℕ) : ∃ h : ℝ, 0 < h ∧ h < q n ∧
      (∀ (t : Icc (0 : ℝ) T) x,
        Integrable (weightedRow a t (centeredRow h t x)) intensity ∧
        (∫ z, weightedRow a t (centeredRow h t x) z ∂intensity) ≤ ρ) ∧
      (∀ t ∈ Icc 0 T, ∀ x,
        |initialFlow h (fun j => f (h * (j : ℝ))) t (cellIndex h x) - heatFlow f t x| ≤ q n) ∧
      (∀ t ∈ Icc 0 T, ∀ x,
        |initialFlow h (fun j => g (h * (j : ℝ))) t (cellIndex h x) - heatFlow g t x| ≤ q n) := by
    have hMesh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have hUpp : ∀ᶠ h : ℝ in 𝓝[>] 0, h < q n := nhdsWithin_le_nhds (Iio_mem_nhds (hq n))
    have hFI := eventually_initialFlow_error_lt_uniform hf hBf (T := T) (hq n)
    have hGI := eventually_initialFlow_error_lt_uniform hg hBg (T := T) (hq n)
    exact (by
      filter_upwards [hMesh, hUpp, hGain, hFI, hGI] with h hh hu hw hfi hgi
      exact ⟨hh, hu, hw, fun t ht x => (hfi t ht x).le, fun t ht x => (hgi t ht x).le⟩ :
      ∀ᶠ h : ℝ in 𝓝[>] 0, _).exists
  choose h hh hUpper hWeight hFI hGI using hSelect
  have hlim : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨squeeze_zero (fun n => (hh n).le) (fun n => (hUpper n).le) hqLim, Eventually.of_forall hh⟩
  choose u' hu' using fun n => exists_regularizedLatticeMild W (hh n) hη
    (fun j => f (h n * (j : ℝ))) b hb (fun j => hBf _) hBb₀ hBb
  choose v' hv' using fun n => exists_regularizedLatticeMild W (hh n) hη
    (fun j => g (h n * (j : ℝ))) c hc (fun j => hBg _) hBc₀ hBc
  intro t ht x
  let t' : Icc (0 : ℝ) T := ⟨t, ht⟩
  have hUlim := hU.lattice_tendstoInMeasure hη hT.le hBf hb hBb₀ hBb hh hlim hu' ha hSmall
    hWeight hqLim (fun n t x => hFI n t t.property x) t' x
  have hVlim := hV.lattice_tendstoInMeasure hη hT.le hBg hc hBc₀ hBc hh hlim hv' ha hSmall
    hWeight hqLim (fun n t x => hGI n t t.property x) t' x
  refine ae_le_of_tendstoInMeasure_pair hUlim hVlim fun n => ?_
  let i := cellIndex (h n) x
  obtain ⟨Y, Z, hY, hZ, _, _, _, _, hYZ⟩ :=
    regularized_lattice_coordinate_comparison W (hh n) hη hT
      (fun j => f (h n * (j : ℝ))) (fun j => g (h n * (j : ℝ))) b c (u' n) (v' n)
      (hu' n) (hv' n) hb hc (fun j => hBf _) (fun j => hBg _) hBb₀ hBc₀ hBb hBc
      (fun j => hfg _) hbc
  filter_upwards [hY i t ht, hZ i t ht, hYZ] with ω hy hz hOrd
  have hi := cellIndex_site (hh n) i
  have hEqU := (hu' n).2.1 ω t (site (h n) i) x hi
  have hEqV := (hv' n).2.1 ω t (site (h n) i) x hi
  exact (hz.trans hEqV).symm.le.trans ((hOrd i t ht).trans (hy.trans hEqU).le)

end SBM
