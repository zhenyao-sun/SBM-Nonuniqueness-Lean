import SBM.SelectionPairDensity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open MeasureTheory Set Filter
open scoped BigOperators Topology BoundedContinuousFunction

namespace SBM.SelectionLimit

open SBM.SelectionPacking

/-- A field profile represented in the uniform norm after multiplication
by the weight `exp (-|x|)`. -/
abbrev WeightedProfile := ℝ →ᵇ ℝ

/-- Read the nonnegative density from a weighted profile. The positive part
extends the proposal quantities continuously to the full normed space. -/
noncomputable def fieldValue (w : WeightedProfile) (x : ℝ) : ℝ :=
  max (Real.exp |x| * w x) 0

theorem fieldValue_nonneg (w : WeightedProfile) (x : ℝ) : 0 ≤ fieldValue w x :=
  le_max_right _ _

theorem fieldValue_le (w : WeightedProfile) (x : ℝ) : fieldValue w x ≤ Real.exp |x| * ‖w‖ := by
  refine max_le ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self (w x)).trans (BoundedContinuousFunction.norm_coe_le_norm w x))
    (Real.exp_pos _).le

theorem continuous_fieldValue : Continuous (fun p : WeightedProfile × ℝ => fieldValue p.1 p.2) :=
  ((Real.continuous_exp.comp (continuous_abs.comp continuous_snd)).mul
    BoundedContinuousFunction.continuous_eval).max continuous_const

/-- Encode a continuous spatial profile in the weight-one norm. -/
noncomputable def weightedProfile (v : ℝ → ℝ) (hv : Continuous v)
    (hbound : BddAbove (range fun x => Real.exp (-|x|) * |v x|)) : WeightedProfile :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.exp (-|x|) * v x)
    ((Real.continuous_exp.comp continuous_abs.neg).mul hv) (Classical.choose hbound)
    fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact Classical.choose_spec hbound (mem_range_self x)

@[simp]
theorem weightedProfile_apply (v : ℝ → ℝ) (hv : Continuous v)
    (hbound : BddAbove (range fun x => Real.exp (-|x|) * |v x|)) (x : ℝ) :
    weightedProfile v hv hbound x = Real.exp (-|x|) * v x := rfl

/-- Comparison in the profile space is exactly comparison in the
weight-one seminorm on the original fields. -/
theorem weightedProfile_dist_le_iff (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hᵤ : BddAbove (range fun x => Real.exp (-|x|) * |u x|))
    (hᵥ : BddAbove (range fun x => Real.exp (-|x|) * |v x|))
    {C : ℝ} (hC : 0 ≤ C) :
    dist (weightedProfile u hu hᵤ) (weightedProfile v hv hᵥ) ≤ C ↔
      ∀ x, Real.exp (-|x|) * |u x - v x| ≤ C := by
  rw [BoundedContinuousFunction.dist_le hC]
  simp only [weightedProfile_apply, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.exp_pos _).le]

theorem fieldValue_weightedProfile (v : ℝ → ℝ) (hv : Continuous v)
    (hbound : BddAbove (range fun x => Real.exp (-|x|) * |v x|))
    (hpos : ∀ x, 0 ≤ v x) (x : ℝ) :
    fieldValue (weightedProfile v hv hbound) x = v x := by
  rw [fieldValue, weightedProfile_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul, max_eq_left (hpos x)]

/-- A translated averaging kernel, using the density recovered from the
weighted profile. -/
noncomputable def kernelAverage (K : ℝ → ℝ) (w : WeightedProfile) (x : ℝ) : ℝ :=
  ∫ z, K z * fieldValue w (x + z)

private theorem kernelAverage_continuous (K : ℝ → ℝ) (hK : Measurable K)
    (hK₀ : ∀ z, 0 ≤ K z) (hKi : Integrable (fun z => K z * Real.exp |z|)) :
    Continuous (fun p : WeightedProfile × ℝ => kernelAverage K p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h1 : ∀ᶠ q : WeightedProfile × ℝ in 𝓝 p, ‖q.1‖ < ‖p.1‖ + 1 :=
    (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const (by linarith))
  have h2 : ∀ᶠ q : WeightedProfile × ℝ in 𝓝 p, |q.2| < |p.2| + 1 :=
    ((continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (by dsimp; linarith))
  let C := Real.exp (|p.2| + 1) * (‖p.1‖ + 1)
  have hC : 0 ≤ C := by positivity
  refine continuousAt_of_dominated (bound := fun z => C * (K z * Real.exp |z|)) ?_ ?_
    (hKi.const_mul C) ?_
  · exact Eventually.of_forall fun q =>
      (hK.mul (continuous_fieldValue.comp (continuous_const.prodMk (continuous_const.add continuous_id))).measurable
        ).aestronglyMeasurable
  · filter_upwards [h1, h2] with q hq1 hq2
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hK₀ z) (fieldValue_nonneg _ _))]
      have hval : fieldValue q.1 (q.2 + z) ≤
          Real.exp (|p.2| + 1 + |z|) * (‖p.1‖ + 1) := by
        refine (fieldValue_le _ _).trans ?_
        exact mul_le_mul (Real.exp_le_exp.mpr ((abs_add_le q.2 z).trans
          (add_le_add_right hq2.le _))) hq1.le (norm_nonneg _) (Real.exp_pos _).le
      calc
        _ ≤ K z * (Real.exp (|p.2| + 1 + |z|) * (‖p.1‖ + 1)) :=
          mul_le_mul_of_nonneg_left hval (hK₀ z)
        _ = _ := by rw [Real.exp_add]; dsimp [C]; ring
  · exact ae_of_all _ fun z =>
      (continuous_const.mul (continuous_fieldValue.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const)))).continuousAt

/-- The mass of the interval centered at the proposed point. -/
noncomputable def localMass (m : ℝ) (w : WeightedProfile) (x : ℝ) : ℝ :=
  ∫ y in Icc (x - Real.sqrt m) (x + Real.sqrt m), fieldValue w y

private theorem localMass_eq_average (m : ℝ) (w : WeightedProfile) (x : ℝ) :
    localMass m w x = kernelAverage
      ((Icc (-Real.sqrt m) (Real.sqrt m)).indicator (fun _ => (1 : ℝ))) w x := by
  have hs : -Real.sqrt m ≤ Real.sqrt m := by linarith [Real.sqrt_nonneg m]
  have hx : x - Real.sqrt m ≤ x + Real.sqrt m := by linarith [Real.sqrt_nonneg m]
  unfold localMass kernelAverage
  calc
    _ = ∫ y in x - Real.sqrt m..x + Real.sqrt m, fieldValue w y := by
      rw [intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]
    _ = ∫ z in -Real.sqrt m..Real.sqrt m, fieldValue w (x + z) := by
      rw [intervalIntegral.integral_comp_add_left]
      simp [sub_eq_add_neg]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      congr 1
      funext z
      classical
      simp [indicator_apply]

theorem continuous_localMass (m : ℝ) :
    Continuous (fun p : WeightedProfile × ℝ => localMass m p.1 p.2) := by
  simp_rw [localMass_eq_average]
  refine kernelAverage_continuous _ (measurable_const.indicator measurableSet_Icc)
    (indicator_nonneg fun _ _ => zero_le_one) ?_
  have hi : IntegrableOn (fun z : ℝ => Real.exp |z|) (Icc (-Real.sqrt m) (Real.sqrt m)) :=
    ((Real.continuous_exp.comp continuous_abs).continuousOn).integrableOn_compact isCompact_Icc
  rw [← integrable_indicator_iff measurableSet_Icc] at hi
  convert hi using 1
  funext z
  classical
  simp [indicator_apply]

private theorem gaussian_weight_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℝ => Real.exp (-a * z ^ 2) * Real.exp |z|) := by
  have hhalf : 0 < a / 2 := by positivity
  refine ((integrable_exp_neg_mul_sq hhalf).const_mul (Real.exp (1 / (2 * a)))).mono'
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul
      (Real.continuous_exp.comp continuous_abs)).aestronglyMeasurable) ?_
  exact ae_of_all _ fun z => by
    have hsq := mul_nonneg (show 0 ≤ a / 2 by positivity) (sq_nonneg (|z| - 1 / a))
    have heq : a / 2 * (|z| - 1 / a) ^ 2 = a / 2 * z ^ 2 - |z| + 1 / (2 * a) := by
      rw [sub_sq, sq_abs]
      field_simp
    rw [heq] at hsq
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith

/-- The Gaussian screening average `B_j^b` at scale `h`. -/
noncomputable def gaussianAverage (b h : ℝ) (w : WeightedProfile) (x : ℝ) : ℝ :=
  h⁻¹ * ∫ y, Real.exp (-b * (y - x) ^ 2 / h) * fieldValue w y

private theorem gaussianAverage_eq_average (b h : ℝ) (w : WeightedProfile) (x : ℝ) :
    gaussianAverage b h w x = h⁻¹ * kernelAverage (fun z => Real.exp (-(b / h) * z ^ 2)) w x := by
  unfold gaussianAverage kernelAverage
  congr 1
  calc
    _ = ∫ z, Real.exp (-b * (x + z - x) ^ 2 / h) * fieldValue w (x + z) :=
      (integral_add_left_eq_self (fun y => Real.exp (-b * (y - x) ^ 2 / h) * fieldValue w y) x).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp
      rw [add_sub_cancel_left]
      congr 2
      ring

theorem continuous_gaussianAverage {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    Continuous (fun p : WeightedProfile × ℝ => gaussianAverage b h p.1 p.2) := by
  simp_rw [gaussianAverage_eq_average]
  refine continuous_const.mul (kernelAverage_continuous _ (by fun_prop)
    (fun _ => (Real.exp_pos _).le) (gaussian_weight_integrable (div_pos hb hh)))


/-- Clamp a screening factor to the unit interval. -/
def clip (a : ℝ) : ℝ := max 0 (min a 1)

private theorem clip_nonneg (a : ℝ) : 0 ≤ clip a := le_max_left _ _
private theorem clip_le_one (a : ℝ) : clip a ≤ 1 := max_le zero_le_one (min_le_right _ _)
private theorem continuous_clip : Continuous clip := continuous_const.max (continuous_id.min continuous_const)

/-- The archived product of local mass, terminal Gaussian, and prefix
Gaussian screening factors. -/
noncomputable def screenCutoff (N : ℕ) (m b c₀ C₀ : ℝ) (w : WeightedProfile) (x : ℝ) : ℝ :=
  clip (localMass m w x / (c₀ * m) - 1) *
    clip (2 - 2 * gaussianAverage b m w x / C₀) *
    ∏ k ∈ Finset.range (N + 1),
      clip (2 - 2 * (∑ j ∈ Finset.range (k + 1), gaussianAverage b (dyadicRadius j) w x) /
        (C₀ * ((k : ℝ) + 1)))

theorem screenCutoff_bounds (N : ℕ) (m b c₀ C₀ : ℝ) (w : WeightedProfile) (x : ℝ) :
    0 ≤ screenCutoff N m b c₀ C₀ w x ∧ screenCutoff N m b c₀ C₀ w x ≤ 1 := by
  unfold screenCutoff
  refine ⟨mul_nonneg (mul_nonneg (clip_nonneg _) (clip_nonneg _))
    (Finset.prod_nonneg fun _ _ => clip_nonneg _), ?_⟩
  refine mul_le_one₀ (mul_le_one₀ (clip_le_one _) (clip_nonneg _) (clip_le_one _))
    (Finset.prod_nonneg fun _ _ => clip_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => clip_nonneg _) (fun _ _ => clip_le_one _)

theorem continuous_screenCutoff (N : ℕ) {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (c₀ C₀ : ℝ) :
    Continuous (fun p : WeightedProfile × ℝ => screenCutoff N m b c₀ C₀ p.1 p.2) := by
  unfold screenCutoff
  refine ((continuous_clip.comp (((continuous_localMass m).div_const _).sub continuous_const)).mul
      (continuous_clip.comp (continuous_const.sub
        ((continuous_const.mul (continuous_gaussianAverage hb hm)).div_const _)))).mul ?_
  refine continuous_finset_prod _ fun k _ => continuous_clip.comp
    (continuous_const.sub ((continuous_const.mul ?_).div_const _))
  exact continuous_finset_sum _ fun j _ =>
    continuous_gaussianAverage hb (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)

/-- The unscreened part `L(v,x)` of the proposal density at a fixed scale. -/
noncomputable def baseDensity (q ell : ℝ) (w : WeightedProfile) (x : ℝ) : ℝ :=
  q ^ (2 * ell) * fieldValue w x * Real.exp (-q * fieldValue w x)

theorem continuous_baseDensity (q ell : ℝ) :
    Continuous (fun p : WeightedProfile × ℝ => baseDensity q ell p.1 p.2) :=
  (continuous_const.mul continuous_fieldValue).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_fieldValue))

theorem baseDensity_bounds {q : ℝ} (hq : 0 < q) (ell : ℝ) (w : WeightedProfile) (x : ℝ) :
    0 ≤ baseDensity q ell w x ∧ baseDensity q ell w x ≤ q ^ (2 * ell) / q := by
  have hR := Real.rpow_nonneg hq.le (2 * ell)
  refine ⟨mul_nonneg (mul_nonneg hR (fieldValue_nonneg _ _)) (Real.exp_pos _).le, ?_⟩
  let a := q * fieldValue w x
  have h : a * Real.exp (-a) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp a]
  rw [le_div_iff₀ hq]
  calc
    _ = q ^ (2 * ell) * (a * Real.exp (-a)) := by
      dsimp [baseDensity, a]
      rw [neg_mul]
      ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h hR

/-- The integral `J(v)` in the screened proposal density. -/
noncomputable def densityNormalizer (q ell : ℝ) (w : WeightedProfile) : ℝ :=
  ∫ x in Icc (-1 : ℝ) 1, baseDensity q ell w x

private theorem finite_proposal_window : volume (Icc (-1 : ℝ) 1) ≠ ⊤ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem continuous_densityNormalizer {q : ℝ} (hq : 0 < q) (ell : ℝ) :
    Continuous (densityNormalizer q ell) := by
  refine continuous_of_dominated (μ := volume.restrict (Icc (-1 : ℝ) 1))
    (F := baseDensity q ell) (bound := fun _ => q ^ (2 * ell) / q) ?_ ?_
    (integrableOn_const finite_proposal_window) ?_
  · intro w
    exact (continuous_baseDensity q ell).comp (continuous_const.prodMk continuous_id)
      |>.aestronglyMeasurable
  · exact fun w => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (baseDensity_bounds hq ell w x).1]
      exact (baseDensity_bounds hq ell w x).2
  · refine ae_of_all _ fun x => ?_
    have hs : Continuous (fun w : WeightedProfile => (w, x)) :=
      continuous_id.prodMk continuous_const
    simpa only [Function.comp_apply] using (continuous_baseDensity q ell).comp hs

/-- The screened proposal density on the fixed spatial window. -/
noncomputable def proposalDensity (N : ℕ) (m b c₀ C₀ q ell : ℝ)
    (w : WeightedProfile) (x : ℝ) : ℝ :=
  screenedProposalDensity (baseDensity q ell w) (screenCutoff N m b c₀ C₀ w) x

theorem continuous_proposalDensity (N : ℕ) {m b q : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hq : 0 < q) (c₀ C₀ ell : ℝ) :
    Continuous (fun p : WeightedProfile × ℝ => proposalDensity N m b c₀ C₀ q ell p.1 p.2) := by
  unfold proposalDensity screenedProposalDensity
  refine ((continuous_baseDensity q ell).div
    (continuous_const.add ((continuous_densityNormalizer hq ell).comp continuous_fst)) ?_).mul
    (continuous_screenCutoff N hm hb c₀ C₀)
  intro p
  have hJ : 0 ≤ densityNormalizer q ell p.1 :=
    integral_nonneg fun x => (baseDensity_bounds hq ell p.1 x).1
  exact ne_of_gt (by change 0 < 1 + densityNormalizer q ell p.1; linarith)

theorem proposalDensity_bounds (N : ℕ) {m b q : ℝ} (hm : 0 < m) (hb : 0 < b) (hq : 0 < q)
    (c₀ C₀ ell : ℝ) (w : WeightedProfile) :
    (∀ x, 0 ≤ proposalDensity N m b c₀ C₀ q ell w x ∧
      proposalDensity N m b c₀ C₀ q ell w x ≤ q ^ (2 * ell) / q) ∧
      IntegrableOn (proposalDensity N m b c₀ C₀ q ell w) (Icc (-1 : ℝ) 1) ∧
      (∫ x in Icc (-1 : ℝ) 1, proposalDensity N m b c₀ C₀ q ell w x) ≤ 1 := by
  have hs : Continuous (fun x : ℝ => (w, x)) := continuous_const.prodMk continuous_id
  have hc : Continuous (baseDensity q ell w) := by
    simpa only [Function.comp_apply] using (continuous_baseDensity q ell).comp hs
  have hi : IntegrableOn (baseDensity q ell w) (Icc (-1 : ℝ) 1) :=
    (integrableOn_const (C := q ^ (2 * ell) / q) finite_proposal_window).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (baseDensity_bounds hq ell w x).1]
        exact (baseDensity_bounds hq ell w x).2)
  obtain ⟨h, hI, hsub⟩ := screened_density_subprobability _ _ hi
    ((continuous_screenCutoff N hm hb c₀ C₀).comp hs).measurable
    (fun x => (baseDensity_bounds hq ell w x).1)
    (fun x => (screenCutoff_bounds N m b c₀ C₀ w x).1)
    (fun x => (screenCutoff_bounds N m b c₀ C₀ w x).2)
  exact ⟨fun x => ⟨(h x).1, (h x).2.trans (baseDensity_bounds hq ell w x).2⟩, hI, hsub⟩


/-- A continuous subprobability density on the spatial proposal window with
a bound uniform in the profile. -/
structure ProposalKernel where
  density : WeightedProfile → ℝ → ℝ
  continuous_density : Continuous (fun p : WeightedProfile × ℝ => density p.1 p.2)
  cap : ℝ
  cap_nonneg : 0 ≤ cap
  nonneg : ∀ w x, 0 ≤ density w x
  density_le : ∀ w x, density w x ≤ cap
  mass_le_one : ∀ w, (∫ x in Icc (-1 : ℝ) 1, density w x) ≤ 1

/-- The archived density is a bounded continuous proposal kernel at every
fixed positive scale. -/
noncomputable def screenedKernel (N : ℕ) {m b q : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hq : 0 < q) (c₀ C₀ ell : ℝ) : ProposalKernel where
  density := proposalDensity N m b c₀ C₀ q ell
  continuous_density := continuous_proposalDensity N hm hb hq c₀ C₀ ell
  cap := q ^ (2 * ell) / q
  cap_nonneg := div_nonneg (Real.rpow_nonneg hq.le _) hq.le
  nonneg w x := (proposalDensity_bounds N hm hb hq c₀ C₀ ell w).1 x |>.1
  density_le w x := (proposalDensity_bounds N hm hb hq c₀ C₀ ell w).1 x |>.2
  mass_le_one w := (proposalDensity_bounds N hm hb hq c₀ C₀ ell w).2.2

/-- The archived parameters `m = 2⁻ᴺ` and `q = m⁻¹ᐟ²`. -/
noncomputable def dyadicScreenedKernel (N : ℕ) {b : ℝ} (hb : 0 < b) (c₀ C₀ ell : ℝ) :
    ProposalKernel := by
  have hm : 0 < dyadicRadius N := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  exact screenedKernel N hm hb (Real.rpow_pos_of_pos hm (-(1 / 2 : ℝ))) c₀ C₀ ell

private noncomputable def proposalVolume : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)

private local instance : IsFiniteMeasure proposalVolume :=
  ⟨by rw [proposalVolume, Measure.restrict_apply_univ]; exact finite_proposal_window.lt_top⟩

namespace ProposalKernel

variable (P : ProposalKernel)

private theorem density_integrable (w : WeightedProfile) : Integrable (P.density w) proposalVolume :=
  (integrable_const P.cap).mono'
    ((P.continuous_density).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (P.nonneg w x)]; exact P.density_le w x)

/-- The integrated one-proposal probability as a bounded continuous test. -/
noncomputable def oneProposal : WeightedProfile →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun w => ∫ x, P.density w x ∂proposalVolume)
    (continuous_of_dominated (μ := proposalVolume) (F := P.density) (bound := fun _ => P.cap)
      (fun w => (density_integrable P w).1)
      (fun w => ae_of_all _ fun x => by rw [Real.norm_of_nonneg (P.nonneg w x)]; exact P.density_le w x)
      (integrable_const _)
      (ae_of_all _ fun x => (P.continuous_density).comp (continuous_id.prodMk continuous_const))) 1
    fun w => by
      rw [Real.norm_of_nonneg (integral_nonneg (P.nonneg w))]
      exact P.mass_le_one w

@[simp]
theorem oneProposal_apply (w : WeightedProfile) :
    P.oneProposal w = ∫ x in Icc (-1 : ℝ) 1, P.density w x := rfl

private noncomputable def pairDensity (W : ℝ × ℝ → ℝ)
    (p : WeightedProfile × WeightedProfile) (z : ℝ × ℝ) : ℝ :=
  W z * (P.density p.1 z.1 * P.density p.2 z.2)

private theorem pairDensity_bound {W : ℝ × ℝ → ℝ} {B : ℝ} (hW : ∀ z, ‖W z‖ ≤ B)
    (p : WeightedProfile × WeightedProfile) (z : ℝ × ℝ) :
    ‖P.pairDensity W p z‖ ≤ B * P.cap ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg (W (0, 0))).trans (hW _)
  rw [pairDensity, norm_mul, Real.norm_of_nonneg (mul_nonneg (P.nonneg _ _) (P.nonneg _ _)), pow_two]
  exact mul_le_mul (hW _) (mul_le_mul (P.density_le _ _) (P.density_le _ _)
    (P.nonneg _ _) P.cap_nonneg) (mul_nonneg (P.nonneg _ _) (P.nonneg _ _)) hB

private theorem pairDensity_measurable {W : ℝ × ℝ → ℝ} (hW : Measurable W)
    (p : WeightedProfile × WeightedProfile) : Measurable (P.pairDensity W p) :=
  hW.mul (((P.continuous_density).comp (continuous_const.prodMk continuous_fst)).measurable.mul
    ((P.continuous_density).comp (continuous_const.prodMk continuous_snd)).measurable)

private theorem pairDensity_continuous (W : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    Continuous (fun p => P.pairDensity W p z) :=
  continuous_const.mul (((P.continuous_density).comp (continuous_fst.prodMk continuous_const)).mul
    ((P.continuous_density).comp (continuous_snd.prodMk continuous_const)))

/-- A bounded measurable spatial test, integrated against two conditionally
independent proposal densities. It is a bounded continuous function of the
two profiles, including when the spatial test is a strip indicator. -/
noncomputable def twoProposal (W : ℝ × ℝ → ℝ) (B : ℝ) (hW : Measurable W)
    (hB : ∀ z, ‖W z‖ ≤ B) : (WeightedProfile × WeightedProfile) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => ∫ z, P.pairDensity W p z ∂proposalVolume.prod proposalVolume)
    (continuous_of_dominated (μ := proposalVolume.prod proposalVolume)
      (F := P.pairDensity W) (bound := fun _ => B * P.cap ^ 2)
      (fun p => (P.pairDensity_measurable hW p).aestronglyMeasurable)
      (fun p => ae_of_all _ (P.pairDensity_bound hB p))
      (integrable_const _) (ae_of_all _ (P.pairDensity_continuous W)))
    (∫ _z, (B * P.cap ^ 2 : ℝ) ∂proposalVolume.prod proposalVolume)
    fun p => norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ (P.pairDensity_bound hB p))

@[simp]
theorem twoProposal_apply (W : ℝ × ℝ → ℝ) (B : ℝ) (hW : Measurable W)
    (hB : ∀ z, ‖W z‖ ≤ B) (u v : WeightedProfile) :
    P.twoProposal W B hW hB (u, v) =
      ∫ z, W z * (P.density u z.1 * P.density v z.2) ∂
        (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1)) := rfl

/-- The integrated joint strip probability. The discontinuity of the strip
test in the spatial variables preserves continuity in the profile variables. -/
noncomputable def stripProposal (r : ℝ) : (WeightedProfile × WeightedProfile) →ᵇ ℝ :=
  P.twoProposal ((proposalStrip r).indicator (fun _ => 1)) 1
    (measurable_const.indicator (proposalStrip_measurable r)) (fun z => by
      classical
      simp only [indicator_apply]
      split <;> norm_num)

end ProposalKernel

/-- The inverse-power weight on two spatial coordinates at a fixed positive
time lag. -/
noncomputable def pairEnergyWeight (m β : ℝ) (l : ℕ) (z : ℝ × ℝ) : ℝ :=
  (max (Real.sqrt (gridLag m l)) |z.1 - z.2|) ^ (-β)

theorem pairEnergyWeight_eq_gridDistance {m β : ℝ} (hm : 0 ≤ m) (x : ℕ → ℝ)
    {i j : ℕ} (hij : j < i) :
    pairEnergyWeight m β (i - j) (x i, x j) = gridDistance m x i j ^ (-β) := by
  rw [gridDistance_of_earlier hm x hij.le]
  rfl

theorem pairEnergyWeight_measurable (m β : ℝ) (l : ℕ) : Measurable (pairEnergyWeight m β l) :=
  (measurable_const.max ((continuous_fst.sub continuous_snd).abs.measurable)).pow_const _

theorem pairEnergyWeight_bound {m β : ℝ} (hm : 0 < m) (hβ : 0 ≤ β) {l : ℕ} (hl : 0 < l)
    (z : ℝ × ℝ) : ‖pairEnergyWeight m β l z‖ ≤ (2 * Real.sqrt m) ^ (-β) := by
  let x (k : ℕ) := if k = 0 then z.2 else z.1
  have h := gridDistance_lower_bound hm.le x hl
  rw [gridDistance_of_earlier hm.le x hl.le] at h
  have hu : 2 * Real.sqrt m ≤ max (Real.sqrt (gridLag m l)) |z.1 - z.2| := by
    simpa [x, Nat.ne_of_gt hl] using h
  have hpos : 0 < 2 * Real.sqrt m := by positivity
  rw [pairEnergyWeight, Real.norm_of_nonneg (Real.rpow_nonneg (hpos.le.trans hu) _)]
  exact Real.rpow_le_rpow_of_exponent_nonpos hpos hu (neg_nonpos.mpr hβ)

/-- A finite grid of weighted profiles with the product norm topology. -/
abbrev FieldGrid (n : ℕ) := Fin n → WeightedProfile

/-- The total proposed mass as a bounded continuous test of the field grid. -/
noncomputable def gridProposalTest (P : ProposalKernel) (n : ℕ) (m : ℝ) : FieldGrid n →ᵇ ℝ :=
  m • ∑ i : Fin n, P.oneProposal.compContinuous ⟨fun w => w i, continuous_apply i⟩

/-- The total ordered-pair energy as a bounded continuous test of the
field grid. Every tested lag is positive. -/
noncomputable def gridEnergyTest (P : ProposalKernel) (n : ℕ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) : FieldGrid n →ᵇ ℝ := by
  classical
  exact m ^ 2 • ∑ i : Fin n, ∑ j : Fin (i : ℕ),
    (P.twoProposal (pairEnergyWeight m β ((i : ℕ) - (j : ℕ))) ((2 * Real.sqrt m) ^ (-β))
      (pairEnergyWeight_measurable m β _)
      (pairEnergyWeight_bound hm hβ (Nat.sub_pos_of_lt j.isLt))
      ).compContinuous
        ⟨fun w => (w i, w (j.castLT (j.isLt.trans i.isLt))),
          (continuous_apply i).prodMk (continuous_apply _)⟩

@[simp]
theorem gridProposalTest_apply (P : ProposalKernel) (n : ℕ) (m : ℝ) (w : FieldGrid n) :
    gridProposalTest P n m w = m * ∑ i : Fin n, P.oneProposal (w i) := by
  simp [gridProposalTest, BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_sum,
    smul_eq_mul]

@[simp]
theorem gridEnergyTest_apply (P : ProposalKernel) (n : ℕ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) (w : FieldGrid n) :
    gridEnergyTest P n hm hβ w = m ^ 2 * ∑ i : Fin n, ∑ j : Fin (i : ℕ),
      ∫ z, pairEnergyWeight m β ((i : ℕ) - (j : ℕ)) z *
        (P.density (w i) z.1 * P.density (w (j.castLT (j.isLt.trans i.isLt))) z.2) ∂
          (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1)) := by
  simp [gridEnergyTest, BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_sum,
    smul_eq_mul]

/-- Weak convergence transfers the two integrated tests on the fixed grid. -/
theorem grid_expectations_tendsto {n : ℕ} [MeasurableSpace (FieldGrid n)]
    [OpensMeasurableSpace (FieldGrid n)] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (FieldGrid n)} {μ : ProbabilityMeasure (FieldGrid n)}
    (hμ : Tendsto μs l (𝓝 μ)) (P : ProposalKernel) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) :
    Tendsto (fun i => ∫ w, gridProposalTest P n m w ∂(μs i : Measure (FieldGrid n))) l
      (𝓝 (∫ w, gridProposalTest P n m w ∂(μ : Measure (FieldGrid n)))) ∧
    Tendsto (fun i => ∫ w, gridEnergyTest P n hm hβ w ∂(μs i : Measure (FieldGrid n))) l
      (𝓝 (∫ w, gridEnergyTest P n hm hβ w ∂(μ : Measure (FieldGrid n)))) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
  exact ⟨ht (gridProposalTest P n m), ht (gridEnergyTest P n hm hβ)⟩


/-- Transfer the strict proposed-mass versus energy margin through weak
convergence on the fixed grid. The assumptions identifying the two
integrals are the sampler's one- and two-proposal law identities. The actual
accepted mass on every approximating law is estimated by finite charging. -/
theorem eventually_gridAccepted_ge_of_weak_limit {n : ℕ} [MeasurableSpace (FieldGrid n)]
    [OpensMeasurableSpace (FieldGrid n)] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (FieldGrid n)} {μ : ProbabilityMeasure (FieldGrid n)}
    (hμ : Tendsto μs l (𝓝 μ)) (P : ProposalKernel) {m β K p : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) (hK : 0 < K) (hp : 0 < p)
    {Ω : Type*} [MeasurableSpace Ω] (Q : ι → Measure Ω)
    (hQ : ∀ i, IsProbabilityMeasure (Q i)) (A : ι → ℕ → Set Ω) (x : ι → ℕ → Ω → ℝ)
    (hA : ∀ i j, MeasurableSet (A i j)) (hx : ∀ i j, Measurable (x i j))
    (hProposalLaw : ∀ i,
      (∫ ω, gridMass m (gridProposals (A i) n ω) ∂Q i) =
        ∫ w, gridProposalTest P n m w ∂(μs i : Measure (FieldGrid n)))
    (hEnergyLaw : ∀ i,
      (∫ ω, proposalEnergy (A i) (x i) n m β ω ∂Q i) =
        ∫ w, gridEnergyTest P n hm hβ w ∂(μs i : Measure (FieldGrid n)))
    (hProposed : p / 4 ≤ ∫ w, gridProposalTest P n m w ∂(μ : Measure (FieldGrid n)))
    (hEnergy : (∫ w, gridEnergyTest P n hm hβ w ∂(μ : Measure (FieldGrid n))) / K ≤ p / 16) :
    ∀ᶠ i in l, p / 8 ≤ ∫ ω, gridMass m (gridAccepted (A i) (x i) n m β K ω) ∂Q i := by
  obtain ⟨hP, hE⟩ := grid_expectations_tendsto hμ P hm hβ
  simp_rw [← hProposalLaw] at hP
  simp_rw [← hEnergyLaw] at hE
  refine eventually_retained_mass_lower hp hP hE hProposed hEnergy ?_
  refine Eventually.of_forall fun i => ?_
  letI := hQ i
  exact integral_gridAccepted_ge (hA i) (hx i) n hm hβ hK

end SBM.SelectionLimit
