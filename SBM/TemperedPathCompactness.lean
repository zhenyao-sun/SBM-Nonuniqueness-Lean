import SBM.Path
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Set Topology
open scoped Uniformity

namespace SBM

/-- Nonnegative time and the whole spatial line. -/
abbrev TemperedSurfaceDomain := Ici (0 : ℝ) × ℝ

/-- Jointly continuous space-time surfaces with the compact-open topology. -/
abbrev TemperedSurface := C(TemperedSurfaceDomain, ℝ)

/-- The compact rectangle used to test equicontinuity. -/
def temperedSurfaceBox (n : ℕ) : Set TemperedSurfaceDomain :=
  {p | (p.1 : ℝ) ≤ n ∧ |p.2| ≤ n}

local instance : ProperSpace (Ici (0 : ℝ)) :=
  ProperSpace.of_isClosed isClosed_Ici

private def surfaceOrigin : TemperedSurfaceDomain := (⟨0, mem_Ici.mpr le_rfl⟩, 0)

private theorem temperedSurfaceBox_eq_closedBall (n : ℕ) :
    temperedSurfaceBox n = Metric.closedBall surfaceOrigin n := by
  ext p
  simp [temperedSurfaceBox, surfaceOrigin, Metric.mem_closedBall, Prod.dist_eq,
    Subtype.dist_eq]

theorem isCompact_temperedSurfaceBox (n : ℕ) : IsCompact (temperedSurfaceBox n) := by
  rw [temperedSurfaceBox_eq_closedBall]
  exact isCompact_closedBall _ _

private theorem exists_subset_temperedSurfaceBox {K : Set TemperedSurfaceDomain}
    (hK : IsCompact K) : ∃ n : ℕ, K ⊆ temperedSurfaceBox n := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall surfaceOrigin
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine ⟨n, ?_⟩
  rw [temperedSurfaceBox_eq_closedBall]
  exact hr.trans (Metric.closedBall_subset_closedBall hn)

/-- Uniform weighted bounds on a countable set of horizons and positive weights.
Smaller weights in this list control the tails at every positive weight. -/
def TemperedSurfaceUniformGrowth (A : Set TemperedSurface) : Prop :=
  ∀ N k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ A, ∀ p : TemperedSurfaceDomain,
    (p.1 : ℝ) ≤ N → Real.exp (-(1 / (k + 1 : ℝ)) * |p.2|) * |f p| ≤ B

theorem TemperedSurfaceUniformGrowth.bound {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (T : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ A, ∀ p : TemperedSurfaceDomain,
      (p.1 : ℝ) ≤ T → Real.exp (-μ * |p.2|) * |f p| ≤ B := by
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hμ
  obtain ⟨B, hB, hbound⟩ := hA N k
  refine ⟨B, hB, fun f hf p hp ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)).trans
    (hbound f hf p (hp.trans hN))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hk.le) (abs_nonneg _)

theorem TemperedSurfaceUniformGrowth.closure {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) : TemperedSurfaceUniformGrowth (closure A) := by
  intro N k
  obtain ⟨B, hB, hbound⟩ := hA N k
  refine ⟨B, hB, fun f hf p hp ↦ ?_⟩
  have hc : Continuous fun g : TemperedSurface =>
      Real.exp (-(1 / (k + 1 : ℝ)) * |p.2|) * |g p| :=
    continuous_const.mul (continuous_eval_const p).abs
  exact closure_minimal (fun g hg ↦ hbound g hg p hp)
    (isClosed_le hc continuous_const) hf

/-- A common positive Hölder exponent and a common constant on a rectangle
supply the equicontinuity hypothesis of the compactness criterion. -/
theorem equicontinuousOn_temperedSurfaceBox_of_holder {A : Set TemperedSurface}
    {n : ℕ} {γ C : ℝ} (hγ : 0 < γ)
    (h : ∀ f ∈ A, ∀ p ∈ temperedSurfaceBox n, ∀ q ∈ temperedSurfaceBox n,
      |f p - f q| ≤ C * dist p q ^ γ) :
    EquicontinuousOn (fun f : A => (f.val : TemperedSurfaceDomain → ℝ))
      (temperedSurfaceBox n) := by
  apply UniformEquicontinuousOn.equicontinuousOn
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
  have hlim : Tendsto (fun r : ℝ ↦ C * r ^ γ) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt, Real.zero_rpow hγ.ne'] using
      ((continuous_const : Continuous fun _ : ℝ ↦ C).mul
        (Real.continuous_rpow_const hγ.le)).continuousAt (x := 0)
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hε))
  have hdist : ∀ᶠ pq : TemperedSurfaceDomain × TemperedSurfaceDomain in 𝓤 TemperedSurfaceDomain,
      dist pq.1 pq.2 < δ := Metric.dist_mem_uniformity hδ
  have hbox : ∀ᶠ pq in 𝓟 (temperedSurfaceBox n ×ˢ temperedSurfaceBox n),
      pq ∈ temperedSurfaceBox n ×ˢ temperedSurfaceBox n := by simp
  filter_upwards [hdist.filter_mono inf_le_left, hbox.filter_mono inf_le_right] with pq hpq hb f
  apply hεU
  change dist (f.val pq.1) (f.val pq.2) < ε
  rw [Real.dist_eq]
  exact (h f.val f.property pq.1 hb.1 pq.2 hb.2).trans_lt
    (hδbound (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hpq))

/-- Equicontinuous restrictions to the rectangles and the growth bounds give
compact closure in the compact-open topology. -/
theorem TemperedSurfaceUniformGrowth.isCompact_closure {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A)
    (heq : ∀ n : ℕ, EquicontinuousOn
      (fun f : A => (f.val : TemperedSurfaceDomain → ℝ)) (temperedSurfaceBox n)) :
    IsCompact (_root_.closure A) := by
  letI : T2Space (UniformOnFun TemperedSurfaceDomain ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      ext p
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦
        mem_sUnion_of_mem (mem_singleton p) isCompact_singleton⟩)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {K : Set TemperedSurfaceDomain | IsCompact K}) (F := fun f : TemperedSurface => ⇑f)
    (fun _ hK ↦ hK) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    ?_ ?_
  · intro K hK
    obtain ⟨n, hn⟩ := exists_subset_temperedSurfaceBox hK
    exact (heq n).mono hn
  · intro _ _ p _
    obtain ⟨B, _, hbound⟩ := hA.bound (p.1 : ℝ) zero_lt_one
    let C := Real.exp |p.2| * B
    refine ⟨Icc (-C) C, isCompact_Icc, fun f hf ↦ abs_le.mp ?_⟩
    have h := mul_le_mul_of_nonneg_left (hbound f hf p le_rfl) (Real.exp_nonneg |p.2|)
    rw [← mul_assoc, ← Real.exp_add] at h
    simpa [C] using h

private theorem exists_temperedTailRadius {a B ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ (2 * B) * Real.exp (-a * R) < ε := by
  have hm : Tendsto (fun r : ℝ ↦ a * r) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have hlim : Tendsto (fun r : ℝ ↦ (2 * B) * Real.exp (-a * r)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).const_mul (2 * B)
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hε)))
  exact ⟨R, (hR R le_rfl).1, (hR R le_rfl).2⟩

private theorem weighted_abs_sub_le_tail {a B r R u v : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hr : R ≤ r)
    (hu : Real.exp (-a * r) * |u| ≤ B)
    (hv : Real.exp (-a * r) * |v| ≤ B) :
    Real.exp (-(2 * a) * r) * |u - v| ≤ (2 * B) * Real.exp (-a * R) := by
  have he : Real.exp (-(2 * a) * r) = Real.exp (-a * r) * Real.exp (-a * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdiff : Real.exp (-a * r) * |u - v| ≤ 2 * B := calc
    Real.exp (-a * r) * |u - v| ≤ Real.exp (-a * r) * (|u| + |v|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_nonneg _)
    _ ≤ 2 * B := by rw [mul_add]; linarith
  rw [he, mul_assoc, mul_comm (2 * B)]
  exact (mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr ha))) (by positivity))

private theorem weighted_abs_le_abs {μ x u : ℝ} (hμ : 0 ≤ μ) :
    Real.exp (-μ * |x|) * |u| ≤ |u| := by
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hμ) (abs_nonneg x))
  simpa using mul_le_mul_of_nonneg_right h (abs_nonneg u)

/-- Compact-open convergence under a common growth bound improves to uniform
convergence on each full weighted time slab. -/
theorem TemperedSurfaceUniformGrowth.eventually_weighted_sub_lt {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) {ι : Type*} {l : Filter ι}
    {F : ι → TemperedSurface} {f : TemperedSurface}
    (hF : Tendsto F l (𝓝 f)) (hmem : ∀ᶠ i in l, F i ∈ A) (hf : f ∈ A)
    (T : ℝ) {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p : TemperedSurfaceDomain, (p.1 : ℝ) ≤ T →
      Real.exp (-μ * |p.2|) * |F i p - f p| < ε := by
  obtain ⟨B, hB, hb⟩ := hA.bound T (show 0 < μ / 2 by positivity)
  obtain ⟨R, _, hR⟩ := exists_temperedTailRadius (B := B) (show 0 < μ / 2 by positivity) hε
  obtain ⟨n, hn⟩ := exists_nat_ge (max T R)
  have hloc := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hF)
    (temperedSurfaceBox n) (isCompact_temperedSurfaceBox n)
  filter_upwards [hmem, Metric.tendstoUniformlyOn_iff.mp hloc ε hε] with i hi hd p hp
  by_cases hx : |p.2| ≤ R
  · have hbox : p ∈ temperedSurfaceBox n :=
      ⟨hp.trans ((le_max_left _ _).trans hn), hx.trans ((le_max_right _ _).trans hn)⟩
    have h := hd p hbox
    rw [dist_comm, Real.dist_eq] at h
    exact (weighted_abs_le_abs hμ.le).trans_lt h
  · have h := weighted_abs_sub_le_tail (a := μ / 2) (by positivity) hB (le_of_lt (lt_of_not_ge hx))
      (hb _ hi p hp) (hb _ hf p hp)
    rw [show 2 * (μ / 2) = μ by ring] at h
    exact h.trans_lt hR

/-- Interpret a surface as a field, using time zero for negative arguments. -/
def TemperedSurface.asPath (f : TemperedSurface) (t x : ℝ) : ℝ :=
  f (⟨max t 0, mem_Ici.mpr (le_max_right _ _)⟩, x)

@[simp] theorem TemperedSurface.asPath_of_nonneg (f : TemperedSurface) {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) :
    f.asPath t x = f (⟨t, mem_Ici.mpr ht⟩, x) := by
  simp [TemperedSurface.asPath, max_eq_left ht]

/-- A jointly continuous member of a uniformly growing family is a tempered path. -/
theorem TemperedSurfaceUniformGrowth.temperedPath {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) {f : TemperedSurface} (hf : f ∈ A) :
    TemperedPath f.asPath := by
  refine ⟨fun t ht ↦ ?_, fun t ht μ hμ ↦ ?_, fun t ht μ hμ ε hε ↦ ?_⟩
  · exact f.continuous.comp (continuous_const.prodMk continuous_id)
  · obtain ⟨B, _, hB⟩ := hA.bound t hμ
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa only [weight, TemperedSurface.asPath_of_nonneg f ht] using
      hB f hf (⟨t, mem_Ici.mpr ht⟩, x) le_rfl
  · obtain ⟨B, hB, hb⟩ := hA.bound (t + 1) (show 0 < μ / 2 by positivity)
    obtain ⟨R, _, hR⟩ := exists_temperedTailRadius (B := B) (show 0 < μ / 2 by positivity) hε
    obtain ⟨n, hn⟩ := exists_nat_ge (max (t + 1) R)
    have huc := (isCompact_temperedSurfaceBox n).uniformContinuousOn_of_continuous
      f.continuous.continuousOn
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun s hs hst x ↦ ?_⟩
    rw [lt_min_iff] at hst
    have hs' : s ≤ t + 1 := by linarith [le_abs_self (s - t)]
    let p : TemperedSurfaceDomain := (⟨s, mem_Ici.mpr hs⟩, x)
    let q : TemperedSurfaceDomain := (⟨t, mem_Ici.mpr ht⟩, x)
    change Real.exp (-μ * |x|) * |f.asPath s x - f.asPath t x| ≤ ε
    rw [TemperedSurface.asPath_of_nonneg f hs, TemperedSurface.asPath_of_nonneg f ht]
    change Real.exp (-μ * |x|) * |f p - f q| ≤ ε
    by_cases hx : |x| ≤ R
    · have hspace := hx.trans ((le_max_right _ _).trans hn)
      have htime := (le_max_left (t + 1) R).trans hn
      have hp : p ∈ temperedSurfaceBox n := ⟨hs'.trans htime, hspace⟩
      have hq : q ∈ temperedSurfaceBox n := ⟨by dsimp [q]; linarith, hspace⟩
      have hdist : dist p q < δ := by
        simpa [p, q, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] using hst.2
      exact (weighted_abs_le_abs hμ.le).trans (by simpa [Real.dist_eq] using (hd p hp q hq hdist).le)
    · have h := weighted_abs_sub_le_tail (a := μ / 2) (by positivity) hB
        (le_of_lt (lt_of_not_ge hx)) (hb _ hf p hs') (hb _ hf q (by dsimp [q]; linarith))
      rw [show 2 * (μ / 2) = μ by ring] at h
      exact h.trans hR.le

/-- A tempered path is represented by its jointly continuous surface. -/
def TemperedPath.toSurface {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) : TemperedSurface where
  toFun p := v p.1 p.2
  continuous_toFun := hv.continuousOn.comp_continuous
    (continuous_subtype_val.prodMap continuous_id) (fun p ↦ ⟨p.1.property, mem_univ _⟩)

@[simp] theorem TemperedPath.toSurface_apply {v : ℝ → ℝ → ℝ} (hv : TemperedPath v)
    (p : TemperedSurfaceDomain) : hv.toSurface p = v p.1 p.2 :=
  rfl

/-- The compactness criterion yields one subsequence for all horizons and all
positive weights, with a limit satisfying the project's tempered path predicate. -/
theorem TemperedSurfaceUniformGrowth.exists_subseq_weightedSup {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A)
    (heq : ∀ n : ℕ, EquicontinuousOn
      (fun f : A => (f.val : TemperedSurfaceDomain → ℝ)) (temperedSurfaceBox n))
    {F : ℕ → TemperedSurface} (hF : ∀ n, F n ∈ A) :
    ∃ (f : TemperedSurface) (σ : ℕ → ℕ), f ∈ _root_.closure A ∧ StrictMono σ ∧
      TemperedPath f.asPath ∧ ∀ T ≥ 0, ∀ μ > 0, ∀ ε > 0,
        ∀ᶠ n in atTop, weightedSup μ T (fun t x ↦ (F (σ n)).asPath t x - f.asPath t x) ≤ ε := by
  obtain ⟨f, hf, σ, hσ, hlim⟩ :=
    (hA.isCompact_closure heq).tendsto_subseq (fun n ↦ subset_closure (hF n))
  refine ⟨f, σ, hf, hσ, hA.closure.temperedPath hf, fun T hT μ hμ ε hε ↦ ?_⟩
  letI : Nonempty (Icc (0 : ℝ) T × ℝ) := ⟨(⟨0, ⟨le_rfl, hT⟩⟩, 0)⟩
  have h := hA.closure.eventually_weighted_sub_lt hlim
    (Eventually.of_forall fun n ↦ subset_closure (hF (σ n))) hf T hμ hε
  filter_upwards [h] with n hn
  apply ciSup_le
  intro p
  have ht : 0 ≤ (p.1 : ℝ) := p.1.property.1
  simpa only [weight, TemperedSurface.asPath_of_nonneg _ ht] using
    (hn (⟨p.1, mem_Ici.mpr ht⟩, p.2) p.1.property.2).le

/-- The weighted uniform coordinate at a given finite horizon, as a bounded
continuous function of time and space. -/
noncomputable def TemperedSurfaceUniformGrowth.weightedSlab {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (T : ℝ) {μ : ℝ} (hμ : 0 < μ) (f : A) :
    BoundedContinuousFunction (Icc (0 : ℝ) T × ℝ) ℝ := by
  let incl : Icc (0 : ℝ) T × ℝ → TemperedSurfaceDomain :=
    fun p ↦ (⟨p.1, mem_Ici.mpr p.1.property.1⟩, p.2)
  have hincl : Continuous incl :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  let g : C(Icc (0 : ℝ) T × ℝ, ℝ) :=
    ⟨fun p ↦ Real.exp (-μ * |p.2|) * f.val (incl p),
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)).mul
        (f.val.continuous.comp hincl)⟩
  let B := (hA.bound T hμ).choose
  have hg (p : Icc (0 : ℝ) T × ℝ) : |g p| ≤ B := by
    simpa [g, B, incl, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using
      (hA.bound T hμ).choose_spec.2 f.val f.property (incl p) p.1.property.2
  exact BoundedContinuousFunction.mkOfBound g (2 * B) (fun p q ↦ by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hg p, hg q]))

theorem TemperedSurfaceUniformGrowth.weightedSlab_apply {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (T : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (f : A) (p : Icc (0 : ℝ) T × ℝ) :
    hA.weightedSlab T hμ f p =
      Real.exp (-μ * |p.2|) * f.val (⟨p.1, mem_Ici.mpr p.1.property.1⟩, p.2) :=
  rfl

/-- The distance on a weighted slab is the project's space-time weighted
supremum of the path difference. -/
theorem TemperedSurfaceUniformGrowth.dist_weightedSlab_eq_weightedSup
    {A : Set TemperedSurface} (hA : TemperedSurfaceUniformGrowth A)
    (T : ℝ) {μ : ℝ} (hμ : 0 < μ) (f g : A) :
    dist (hA.weightedSlab T hμ f) (hA.weightedSlab T hμ g) =
      weightedSup μ T (fun t x ↦ f.val.asPath t x - g.val.asPath t x) := by
  rw [BoundedContinuousFunction.dist_eq_iSup, weightedSup]
  congr 1
  funext p
  simp only [Real.dist_eq, TemperedSurfaceUniformGrowth.weightedSlab_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.exp_nonneg _), weight,
    TemperedSurface.asPath_of_nonneg _ p.1.property.1]

theorem TemperedSurfaceUniformGrowth.continuous_weightedSlab {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (T : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (hA.weightedSlab T hμ) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (Subtype.val : A → TemperedSurface) (𝓝 f) (𝓝 f.val) :=
    continuous_subtype_val.continuousAt
  have h := hA.eventually_weighted_sub_lt hlim (Eventually.of_forall Subtype.property)
    f.property T hμ (show 0 < ε / 2 by positivity)
  filter_upwards [h] with g hg
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (C := ε / 2) (by positivity)).2 ?_)
    (by linarith)
  intro p
  simp only [Real.dist_eq, TemperedSurfaceUniformGrowth.weightedSlab_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.exp_nonneg _)]
  exact (hg (⟨p.1, mem_Ici.mpr p.1.property.1⟩, p.2) p.1.property.2).le

/-- Compactness in the product of weighted supremum-norm spaces. The index
can include every finite horizon and every positive weight simultaneously. -/
theorem TemperedSurfaceUniformGrowth.isCompact_weightedSlabs {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A)
    (heq : ∀ n : ℕ, EquicontinuousOn
      (fun f : A => (f.val : TemperedSurfaceDomain → ℝ)) (temperedSurfaceBox n))
    {ι : Type*} (T μ : ι → ℝ) (hμ : ∀ i, 0 < μ i) :
    IsCompact (range (fun f : _root_.closure A ↦
      (fun i : ι ↦ hA.closure.weightedSlab (T i) (hμ i) f))) := by
  letI : CompactSpace (_root_.closure A) := isCompact_iff_compactSpace.mp (hA.isCompact_closure heq)
  exact isCompact_range (continuous_pi fun i ↦ hA.closure.continuous_weightedSlab (T i) (hμ i))

end SBM
