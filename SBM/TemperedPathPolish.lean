import SBM.TemperedPathCompactness
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Polish

open Filter Set Topology TopologicalSpace
open scoped ZeroAtInfty

namespace SBM

/-- The time slab and full spatial line used for one coordinate of the path topology. -/
abbrev TemperedSlab (T : ℝ) := Icc (0 : ℝ) T × ℝ

private theorem secondCountable_onePoint_of_proper {X : Type*} [MetricSpace X]
    [ProperSpace X] [SecondCountableTopology X] (o : X) :
    SecondCountableTopology (OnePoint X) := by
  let c : X → OnePoint X := (↑)
  let V : ℕ → Set (OnePoint X) := fun n ↦ (c '' Metric.closedBall o n)ᶜ
  let S : Set (Set (OnePoint X)) := ((fun U ↦ c '' U) '' countableBasis X) ∪ range V
  have hV (n : ℕ) : IsOpen (V n) :=
    OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  refine (isTopologicalBasis_of_isOpen_of_nhds (s := S) ?_ ?_).secondCountableTopology
    (((countable_countableBasis X).image _).union (countable_range _))
  · rintro U (⟨W, hW, rfl⟩ | ⟨n, rfl⟩)
    · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_of_mem_countableBasis hW)
    · exact hV n
  · intro x U hx hU
    rcases x with _ | x
    · have hmem := (OnePoint.hasBasis_nhds_infty.mem_iff.mp (hU.mem_nhds hx))
      obtain ⟨K, ⟨_, hK⟩, hKU⟩ := hmem
      obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall o
      obtain ⟨n, hn⟩ := exists_nat_ge r
      refine ⟨V n, Or.inr (mem_range_self n), ?_, ?_⟩
      · exact OnePoint.infty_notMem_image_coe
      · intro z hz
        apply hKU
        rcases z with _ | z
        · exact Or.inr (mem_singleton _)
        · refine Or.inl ⟨z, ?_, rfl⟩
          exact fun hzk ↦ hz (mem_image_of_mem c (hr.trans (Metric.closedBall_subset_closedBall hn) hzk))
    · obtain ⟨W, hW, hxW, hWU⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
        ((hU.preimage OnePoint.continuous_coe).mem_nhds hx)
      exact ⟨c '' W, Or.inl (mem_image_of_mem _ hW), mem_image_of_mem _ hxW,
        image_subset_iff.mpr hWU⟩

private def extendVanishing {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : C₀(X, ℝ)) : C(OnePoint X, ℝ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0
    (by simpa only [coclosedCompact_eq_cocompact] using zero_at_infty f)

private theorem isEmbedding_extendVanishing {X : Type*} [TopologicalSpace X] [T2Space X] :
    IsEmbedding (extendVanishing (X := X)) := by
  refine ⟨?_, ?_⟩
  · refine isInducing_iff_nhds.mpr fun f ↦ ?_
    -- The compactified domain has uniform convergence on its whole space.
    have hunif {L : Filter C₀(X, ℝ)} :
        Tendsto extendVanishing L (𝓝 (extendVanishing f)) ↔
          Tendsto id L (𝓝 f) := by
      rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn,
        ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly, ← tendstoUniformlyOn_univ]
      constructor
      · intro h
        have hh := Metric.tendstoUniformlyOn_iff.mp (h univ isCompact_univ)
        apply Metric.tendstoUniformlyOn_iff.mpr
        intro ε hε
        filter_upwards [hh ε hε] with i hi x _
        exact hi (x : OnePoint X) (mem_univ _)
      · intro h K _
        apply Metric.tendstoUniformlyOn_iff.mpr
        intro ε hε
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with i hi x _
        rcases x with _ | x
        · change dist (0 : ℝ) 0 < ε
          rwa [dist_self]
        · exact hi x (mem_univ _)
    apply le_antisymm
    · exact Filter.tendsto_iff_comap.mp (hunif.mpr tendsto_id)
    · exact hunif.mp tendsto_comap
  · intro f g h
    ext x
    exact DFunLike.congr_fun h (x : OnePoint X)

private instance slabProperSpace (n : ℕ) : ProperSpace (TemperedSlab n) :=
  letI : ProperSpace (Icc (0 : ℝ) (n : ℝ)) := ProperSpace.of_isClosed isClosed_Icc
  inferInstance

private instance slabZeroSecondCountable (n : ℕ) :
    SecondCountableTopology C₀(TemperedSlab n, ℝ) := by
  let o : TemperedSlab n := (⟨0, ⟨le_rfl, by positivity⟩⟩, 0)
  letI := secondCountable_onePoint_of_proper o
  exact isEmbedding_extendVanishing.secondCountableTopology

/-- A decreasing sequence of strictly positive weights cofinal at zero. -/
noncomputable def temperedPathExponent (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem temperedPathExponent_pos (n : ℕ) : 0 < temperedPathExponent n := by
  unfold temperedPathExponent
  positivity

/-- Complete separable ambient product of weighted, spatially vanishing slabs. -/
abbrev TemperedSlabSequence := (n : ℕ) → C₀(TemperedSlab n, ℝ)

/-- Restrict the time coordinate to a smaller horizon. -/
def restrictTemperedSlab {m n : ℕ} (hmn : m ≤ n) (p : TemperedSlab m) : TemperedSlab n :=
  (⟨p.1, ⟨p.1.property.1, p.1.property.2.trans (by exact_mod_cast hmn)⟩⟩, p.2)

/-- Restrictions of one field must agree after changing the spatial weight. -/
def CompatibleTemperedSlabs : Set TemperedSlabSequence :=
  {g | ∀ (m n : ℕ) (hmn : m ≤ n) (p : TemperedSlab m),
    g m p = Real.exp (-(temperedPathExponent m - temperedPathExponent n) * |p.2|) *
      g n (restrictTemperedSlab hmn p)}

theorem isClosed_compatibleTemperedSlabs : IsClosed CompatibleTemperedSlabs := by
  have heval (n : ℕ) (p : TemperedSlab n) :
      Continuous fun g : TemperedSlabSequence ↦ g n p :=
    ((BoundedContinuousFunction.continuous_eval_const (x := p)).comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp (continuous_apply n)
  have heq : CompatibleTemperedSlabs =
     ⋂ m : ℕ, ⋂ n : ℕ, ⋂ hmn : m ≤ n, ⋂ p : TemperedSlab m,
       {g | g m p = Real.exp (-(temperedPathExponent m - temperedPathExponent n) * |p.2|) *
          g n (restrictTemperedSlab hmn p)} := by
    ext g
    simp [CompatibleTemperedSlabs]
  rw [heq]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun hmn ↦
    isClosed_iInter fun p ↦ isClosed_eq (heval m p)
      (continuous_const.mul (heval n (restrictTemperedSlab hmn p)))

/-- The path space realized as compatible sequences of weighted restrictions. -/
abbrev TemperedPathSpace : Type := ↥CompatibleTemperedSlabs

private instance : PolishSpace TemperedSlabSequence := inferInstance

instance instPolishSpaceTemperedPathSpace : PolishSpace TemperedPathSpace :=
  isClosed_compatibleTemperedSlabs.polishSpace

private theorem temperedPathExponent_antitone : Antitone temperedPathExponent := by
  intro m n hmn
  unfold temperedPathExponent
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)

private def slabPoint (p : TemperedSurfaceDomain) (n : ℕ) (hp : (p.1 : ℝ) ≤ n) :
    TemperedSlab n :=
  (⟨p.1, ⟨p.1.property, hp⟩⟩, p.2)

private noncomputable def slabRead (u : TemperedPathSpace) (n : ℕ) (p : TemperedSlab n) : ℝ :=
  Real.exp (temperedPathExponent n * |p.2|) * u.val n p

private theorem slabRead_restrict (u : TemperedPathSpace) {m n : ℕ} (hmn : m ≤ n)
    (p : TemperedSlab m) :
    slabRead u m p = slabRead u n (restrictTemperedSlab hmn p) := by
  unfold slabRead
  have h := u.property
  change ∀ (m n : ℕ) (hmn : m ≤ n) (p : TemperedSlab m), _ at h
  rw [h m n hmn p, ← mul_assoc, ← Real.exp_add]
  congr 2
  change _ = temperedPathExponent n * |p.2|
  ring

private noncomputable def pathPointIndex (p : TemperedSurfaceDomain) : ℕ :=
  ⌈(p.1 : ℝ)⌉₊

private theorem le_pathPointIndex (p : TemperedSurfaceDomain) : (p.1 : ℝ) ≤ pathPointIndex p :=
  Nat.le_ceil _

/-- Evaluate a compatible sequence by undoing the weight at any slab containing the time. -/
noncomputable def TemperedPathSpace.eval (u : TemperedPathSpace) (p : TemperedSurfaceDomain) : ℝ :=
  slabRead u (pathPointIndex p) (slabPoint p _ (le_pathPointIndex p))

private theorem TemperedPathSpace.eval_eq_slabRead (u : TemperedPathSpace) (p : TemperedSurfaceDomain)
    (n : ℕ) (hp : (p.1 : ℝ) ≤ n) :
    u.eval p = Real.exp (temperedPathExponent n * |p.2|) * u.val n (slabPoint p n hp) := by
  unfold TemperedPathSpace.eval
  change _ = slabRead u n (slabPoint p n hp)
  rw [slabRead_restrict u (le_max_left (pathPointIndex p) n),
    slabRead_restrict u (le_max_right (pathPointIndex p) n)]
  rfl

/-- Point evaluation on the path space is continuous. -/
theorem TemperedPathSpace.continuous_eval (p : TemperedSurfaceDomain) :
    Continuous fun u : TemperedPathSpace ↦ u.eval p := by
  let n := pathPointIndex p
  have hs :
      Continuous fun u : TemperedPathSpace ↦ u.val n (slabPoint p n (le_pathPointIndex p)) :=
    ((BoundedContinuousFunction.continuous_eval_const).comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp
      ((continuous_apply n).comp continuous_subtype_val)
  exact continuous_const.mul hs

private def clampSlab (n : ℕ) (p : TemperedSurfaceDomain) : TemperedSlab n :=
  (⟨min (p.1 : ℝ) n, ⟨le_min p.1.property (by positivity), min_le_right _ _⟩⟩, p.2)

private theorem continuous_clampSlab (n : ℕ) : Continuous (clampSlab n) :=
  (((continuous_subtype_val.comp continuous_fst).min continuous_const).subtype_mk _).prodMk
    continuous_snd

/-- Compatible restrictions reconstruct a jointly continuous nonnegative-time surface. -/
noncomputable def TemperedPathSpace.toSurface (u : TemperedPathSpace) : TemperedSurface where
  toFun := u.eval
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨n, hn⟩ := exists_nat_gt (p.1 : ℝ)
    have hc : Continuous fun q : TemperedSurfaceDomain ↦ slabRead u n (clampSlab n q) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)).mul
        ((map_continuous (u.val n)).comp (continuous_clampSlab n))
    refine hc.continuousAt.congr ?_
    filter_upwards [((isOpen_lt (continuous_subtype_val.comp continuous_fst)
      continuous_const).mem_nhds hn : ∀ᶠ q : TemperedSurfaceDomain in 𝓝 p, (q.1 : ℝ) < n)]
      with q hq
    rw [u.eval_eq_slabRead q n hq.le]
    unfold slabRead
    congr 1
    apply congrArg (u.val n)
    apply Prod.ext
    · apply Subtype.ext
      exact min_eq_left hq.le
    · rfl

private theorem abs_zeroAtInfty_apply_le (n : ℕ) (g : C₀(TemperedSlab n, ℝ))
    (p : TemperedSlab n) : |g p| ≤ dist g 0 := by
  have h := BoundedContinuousFunction.dist_coe_le_dist
    (f := g.toBCF) (g := (0 : C₀(TemperedSlab n, ℝ)).toBCF) p
  change dist (g p) ((0 : C₀(TemperedSlab n, ℝ)) p) ≤ dist g 0 at h
  simpa [Real.dist_eq] using h

/-- Evaluation on a slab recovers its weighted coordinate. -/
theorem TemperedPathSpace.weighted_eval_eq_coordinate (u : TemperedPathSpace) (n : ℕ)
    (p : TemperedSlab n) :
    Real.exp (-temperedPathExponent n * |p.2|) *
        u.eval (⟨p.1, p.1.property.1⟩, p.2) = u.val n p := by
  rw [u.eval_eq_slabRead _ n p.1.property.2, ← mul_assoc, ← Real.exp_add]
  simp [slabPoint]

theorem TemperedPathSpace.eval_injective :
    Function.Injective (TemperedPathSpace.eval : TemperedPathSpace → TemperedSurfaceDomain → ℝ) := by
  intro u v h
  apply Subtype.ext
  funext n
  ext p
  rw [← u.weighted_eval_eq_coordinate, ← v.weighted_eval_eq_coordinate, h]

theorem TemperedPathSpace.uniformGrowth_toSurface (u : TemperedPathSpace) :
    TemperedSurfaceUniformGrowth {u.toSurface} := by
  intro N k
  let n := max N k
  refine ⟨dist (u.val n) 0, dist_nonneg, ?_⟩
  intro f hf p hp
  have hpn : (p.1 : ℝ) ≤ n := hp.trans (by exact_mod_cast le_max_left N k)
  have hk := temperedPathExponent_antitone (le_max_right N k)
  rw [mem_singleton_iff.mp hf]
  change Real.exp (-temperedPathExponent k * |p.2|) * |u.eval p| ≤ _
  calc
    _ ≤ Real.exp (-temperedPathExponent n * |p.2|) * |u.eval p| :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hk) (abs_nonneg _))) (abs_nonneg _)
    _ = |u.val n (slabPoint p n hpn)| := by
      have h := congrArg abs (u.weighted_eval_eq_coordinate n (slabPoint p n hpn))
      simpa [slabPoint, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using h
    _ ≤ dist (u.val n) 0 := abs_zeroAtInfty_apply_le _ _ _

/-- Every point of the complete path space is a project tempered path. -/
theorem TemperedPathSpace.temperedPath (u : TemperedPathSpace) :
    TemperedPath u.toSurface.asPath :=
  u.uniformGrowth_toSurface.temperedPath (mem_singleton _)

private noncomputable def weightedPathSlice {v : ℝ → ℝ → ℝ} (hv : TemperedPath v)
    {μ : ℝ} (hμ : 0 < μ) (t : Ici (0 : ℝ)) : BoundedContinuousFunction ℝ ℝ := by
  let g : C(ℝ, ℝ) :=
    ⟨fun x ↦ Real.exp (-μ * |x|) * v t x,
      (Real.continuous_exp.comp (continuous_const.mul continuous_id.abs)).mul (hv.1 t t.property)⟩
  let B := (hv.2.1 t t.property μ hμ).choose
  have hg (x : ℝ) : |g x| ≤ B := by
    simpa [g, B, weight, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using
      (hv.2.1 t t.property μ hμ).choose_spec (mem_range_self x)
  exact BoundedContinuousFunction.mkOfBound g (2 * B) (fun x y ↦
    (Real.dist_eq (g x) (g y)) ▸ (abs_sub _ _).trans (by linarith [hg x, hg y]))

private theorem weightedPathSlice_apply {v : ℝ → ℝ → ℝ} (hv : TemperedPath v)
    {μ : ℝ} (hμ : 0 < μ) (t : Ici (0 : ℝ)) (x : ℝ) :
    weightedPathSlice hv hμ t x = Real.exp (-μ * |x|) * v t x :=
  rfl

private theorem continuous_weightedPathSlice {v : ℝ → ℝ → ℝ} (hv : TemperedPath v)
    {μ : ℝ} (hμ : 0 < μ) : Continuous (weightedPathSlice hv hμ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := hv.2.2 t t.property μ hμ (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun s hs ↦ lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)⟩
  apply (BoundedContinuousFunction.dist_le (C := ε / 2) (by positivity)).mpr
  intro x
  simpa only [weightedPathSlice_apply, Real.dist_eq, ← mul_sub, abs_mul, weight,
    abs_of_nonneg (Real.exp_nonneg _)] using
    hh s s.property (by simpa only [Subtype.dist_eq, Real.dist_eq] using hs) x

/-- A tempered path has a common bound over each finite time interval at every positive weight. -/
theorem TemperedPath.uniformGrowth_toSurface {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) :
    TemperedSurfaceUniformGrowth {hv.toSurface} := by
  intro N k
  have hμ : 0 < (1 / (k + 1 : ℝ)) := by positivity
  letI : CompactSpace (Icc (0 : ℝ) (N : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : Icc (0 : ℝ) (N : ℝ) → ℝ := fun t ↦
    ‖weightedPathSlice hv hμ ⟨t, t.property.1⟩‖
  have hgc : Continuous g := ((continuous_weightedPathSlice hv hμ).comp
    (continuous_subtype_val.subtype_mk _)).norm
  obtain ⟨B, hB⟩ := (isCompact_range hgc).bddAbove
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro f hf p hp
  rw [mem_singleton_iff.mp hf]
  let t : Icc (0 : ℝ) (N : ℝ) := ⟨p.1, ⟨p.1.property, hp⟩⟩
  have hnorm := BoundedContinuousFunction.norm_coe_le_norm
    (weightedPathSlice hv hμ p.1) p.2
  have hg : g t ≤ B := hB (mem_range_self t)
  have hV : |weightedPathSlice hv hμ p.1 p.2| ≤ max B 0 :=
    hnorm.trans (hg.trans (le_max_left _ _))
  simpa [weightedPathSlice_apply, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using hV

private theorem weightedSlab_vanishes {A : Set TemperedSurface} (hA : TemperedSurfaceUniformGrowth A)
    (f : A) (T : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (hA.weightedSlab T hμ f) (cocompact (TemperedSlab T)) (𝓝 0) := by
  obtain ⟨B, _, hb⟩ := hA.bound T (show 0 < μ / 2 by positivity)
  have hlim : Tendsto (fun r : ℝ ↦ Real.exp (-(μ / 2) * r) * B) atTop (𝓝 0) := by
    have hm : Tendsto (fun r : ℝ ↦ (μ / 2) * r) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa only [Function.comp_apply, neg_mul, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).mul_const B
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  let K : Set (TemperedSlab T) := univ ×ˢ Icc (-R) R
  letI : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  filter_upwards [hK.compl_mem_cocompact] with p hp
  have hpR : R ≤ |p.2| := le_of_lt (lt_of_not_ge (fun h ↦ hp ⟨mem_univ _, abs_le.mp h⟩))
  have he : Real.exp (-μ * |p.2|) =
      Real.exp (-(μ / 2) * |p.2|) * Real.exp (-(μ / 2) * |p.2|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.dist_eq, sub_zero, TemperedSurfaceUniformGrowth.weightedSlab_apply, abs_mul,
    abs_of_nonneg (Real.exp_nonneg _), he, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hb f.val f.property (⟨p.1, p.1.property.1⟩, p.2)
    p.1.property.2) (Real.exp_nonneg _)).trans_lt (hR _ hpR)

private noncomputable def vanishingSlab {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (T : ℝ) {μ : ℝ} (hμ : 0 < μ) (f : A) :
    C₀(TemperedSlab T, ℝ) :=
  ⟨(hA.weightedSlab T hμ f).toContinuousMap, weightedSlab_vanishes hA f T hμ⟩

private theorem vanishingSlab_apply {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (T : ℝ) {μ : ℝ} (hμ : 0 < μ) (f : A)
    (p : TemperedSlab T) :
    vanishingSlab hA T hμ f p = Real.exp (-μ * |p.2|) * f.val (⟨p.1, p.1.property.1⟩, p.2) :=
  rfl

private theorem continuous_vanishingSlab {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (T : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (vanishingSlab hA T hμ) := by
  rw [ZeroAtInftyContinuousMap.isometry_toBCF.isEmbedding.continuous_iff]
  exact hA.continuous_weightedSlab T hμ

/-- A uniformly growing continuous surface gives compatible weighted restrictions. -/
noncomputable def TemperedSurfaceUniformGrowth.toPathSpace {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (f : A) : TemperedPathSpace :=
  ⟨fun n ↦ vanishingSlab hA n (temperedPathExponent_pos n) f, by
    intro m n hmn p
    simp only [vanishingSlab_apply]
    rw [← mul_assoc, ← Real.exp_add]
    change _ = Real.exp (_ + -temperedPathExponent n * |p.2|) * f.val _
    congr 2
    ring⟩

theorem TemperedSurfaceUniformGrowth.continuous_toPathSpace {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) : Continuous hA.toPathSpace :=
  (continuous_pi fun (n : ℕ) ↦ continuous_vanishingSlab hA n (temperedPathExponent_pos n)).subtype_mk _

@[simp] theorem TemperedSurfaceUniformGrowth.eval_toPathSpace {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A) (f : A) (p : TemperedSurfaceDomain) :
    (hA.toPathSpace f).eval p = f.val p := by
  rw [(hA.toPathSpace f).eval_eq_slabRead p (pathPointIndex p) (le_pathPointIndex p)]
  change _ * vanishingSlab hA _ (temperedPathExponent_pos _) f _ = _
  rw [vanishingSlab_apply, ← mul_assoc, ← Real.exp_add]
  simp [slabPoint]
  rfl

/-- Represent an existing project tempered path by a point of the Polish space. -/
noncomputable def TemperedPath.toPathSpace {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) :
    TemperedPathSpace :=
  hv.uniformGrowth_toSurface.toPathSpace ⟨hv.toSurface, mem_singleton _⟩

@[simp] theorem TemperedPath.eval_toPathSpace {v : ℝ → ℝ → ℝ} (hv : TemperedPath v)
    (p : TemperedSurfaceDomain) : hv.toPathSpace.eval p = v p.1 p.2 :=
  hv.uniformGrowth_toSurface.eval_toPathSpace _ p

/-- The archive's Hölder and growth conditions give a compact subset of the Polish path space. -/
theorem TemperedSurfaceUniformGrowth.isCompact_toPathSpace_closure {A : Set TemperedSurface}
    (hA : TemperedSurfaceUniformGrowth A)
    (heq : ∀ n : ℕ, EquicontinuousOn (fun f : A ↦ (f.val : TemperedSurfaceDomain → ℝ))
      (temperedSurfaceBox n)) :
    IsCompact (range hA.closure.toPathSpace) := by
  letI : CompactSpace (_root_.closure A) := isCompact_iff_compactSpace.mp (hA.isCompact_closure heq)
  exact isCompact_range hA.closure.continuous_toPathSpace

/-- The coordinate uniform distance is exactly the corresponding project seminorm. -/
theorem TemperedPathSpace.dist_coordinate_eq_weightedSup (u v : TemperedPathSpace) (n : ℕ) :
    dist (u.val n) (v.val n) =
      weightedSup (temperedPathExponent n) n
        (fun t x ↦ u.toSurface.asPath t x - v.toSurface.asPath t x) := by
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, BoundedContinuousFunction.dist_eq_iSup,
    weightedSup]
  congr 1
  funext p
  change dist (u.val n p) (v.val n p) = _
  rw [← u.weighted_eval_eq_coordinate, ← v.weighted_eval_eq_coordinate, Real.dist_eq, ← mul_sub,
    abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  simp only [weight, TemperedSurface.asPath_of_nonneg _ p.1.property.1]
  rfl

private theorem exists_temperedCoordinate (T : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ n : ℕ, T ≤ n ∧ temperedPathExponent n ≤ μ := by
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hμ
  exact ⟨max N k, hN.trans (by exact_mod_cast le_max_left N k),
    (temperedPathExponent_antitone (le_max_right N k)).trans hk.le⟩

private theorem weightedSup_sub_le_dist_coordinate (u v : TemperedPathSpace)
    {T μ : ℝ} (hT : 0 ≤ T) {n : ℕ} (hTn : T ≤ n) (hnμ : temperedPathExponent n ≤ μ) :
    weightedSup μ T (fun t x ↦ u.toSurface.asPath t x - v.toSurface.asPath t x) ≤
      dist (u.val n) (v.val n) := by
  letI : Nonempty (TemperedSlab T) := ⟨(⟨0, ⟨le_rfl, hT⟩⟩, 0)⟩
  apply ciSup_le
  intro p
  let q : TemperedSlab n := (⟨p.1, ⟨p.1.property.1, p.1.property.2.trans hTn⟩⟩, p.2)
  let r : TemperedSurfaceDomain := (⟨p.1, p.1.property.1⟩, p.2)
  simp only [weight, TemperedSurface.asPath_of_nonneg _ p.1.property.1]
  change Real.exp (-μ * |p.2|) * |u.eval r - v.eval r| ≤ _
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hnμ) (abs_nonneg _))) (abs_nonneg _)).trans ?_
  have h := BoundedContinuousFunction.dist_coe_le_dist
    (f := (u.val n).toBCF) (g := (v.val n).toBCF) q
  change dist (u.val n q) (v.val n q) ≤ dist (u.val n) (v.val n) at h
  rw [← u.weighted_eval_eq_coordinate, ← v.weighted_eval_eq_coordinate, Real.dist_eq, ← mul_sub,
    abs_mul, abs_of_nonneg (Real.exp_nonneg _)] at h
  exact h

/-- The Polish topology tests uniform convergence at every finite horizon and positive weight. -/
theorem TemperedPathSpace.tendsto_iff_weightedSup {ι : Type*} {l : Filter ι}
    {F : ι → TemperedPathSpace} {u : TemperedPathSpace} :
    Tendsto F l (𝓝 u) ↔ ∀ T ≥ 0, ∀ μ > 0,
      Tendsto (fun i ↦ weightedSup μ T
        (fun t x ↦ (F i).toSurface.asPath t x - u.toSurface.asPath t x)) l (𝓝 0) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  constructor
  · intro h T hT μ hμ
    obtain ⟨n, hTn, hnμ⟩ := exists_temperedCoordinate T hμ
    apply squeeze_zero
    · intro i
      unfold weightedSup
      exact Real.iSup_nonneg fun p ↦ by unfold weight; positivity
    · intro i
      exact weightedSup_sub_le_dist_coordinate (F i) u hT hTn hnμ
    · simpa using (h n).dist (tendsto_const_nhds : Tendsto (fun _ : ι ↦ u.val n) l (𝓝 (u.val n)))
  · intro h n
    apply (tendsto_iff_dist_tendsto_zero).mpr
    simpa only [TemperedPathSpace.dist_coordinate_eq_weightedSup] using
      h n (by positivity) (temperedPathExponent n) (temperedPathExponent_pos n)

/-- A compatible complete metric for the weighted tempered path topology. -/
noncomputable def temperedPathCompleteMetric : MetricSpace TemperedPathSpace :=
  completelyMetrizableMetric TemperedPathSpace

theorem complete_temperedPathCompleteMetric :
    @CompleteSpace TemperedPathSpace temperedPathCompleteMetric.toUniformSpace :=
  complete_completelyMetrizableMetric TemperedPathSpace

end SBM
