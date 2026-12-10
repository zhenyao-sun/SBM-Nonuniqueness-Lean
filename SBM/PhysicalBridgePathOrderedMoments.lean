import SBM.PhysicalBridgePathFiniteLaw
import SBM.PhysicalBridgeSimplexPower
import SBM.PointSourcePhysicalCompactLowerTransfer

open MeasureTheory ProbabilityTheory Set
open scoped Nat BigOperators

namespace SBM

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (W : PhysicalBridgeDrivingLaw μ)

omit [IsProbabilityMeasure μ] in
private theorem measurable_bridge_endpoint_time (a s y : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × Ω =>
      physicalBridgePath W a s y p.1.1 p.2 p.1.2) := by
  unfold physicalBridgePath
  have hm : Measurable (fun p : (ℝ × ℝ) × Ω => (p.1.2 - a) / (s - a)) :=
    (measurable_fst.snd.sub_const _).div_const _
  have hB : Measurable (fun p : (ℝ × ℝ) × Ω =>
      W.process (Real.toNNReal (p.1.2 - a)) p.2) :=
    W.measurable_process.comp
      ((continuous_real_toNNReal.measurable.comp (measurable_fst.snd.sub_const _)).prodMk measurable_snd)
  exact ((measurable_const.add (hm.mul (measurable_fst.fst.sub_const _))).add hB).sub
    (hm.mul ((measurable_physicalBridgeDrivingLaw_process W _).comp measurable_snd))

/-- The product of the path potential evaluated at a finite time mesh. -/
noncomputable def physicalBridgeMeshProduct {n : ℕ} (A : ℝ × ℝ → ℝ)
    (a s y x : ℝ) (t : Fin n → ℝ) (ω : Ω) : ℝ :=
  ∏ i, A (t i, physicalBridgePath W a s y x ω (t i))

omit [IsProbabilityMeasure μ] in
theorem measurable_physicalBridgeMeshProduct {n : ℕ} {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    (a s y : ℝ) :
    Measurable (fun p : (ℝ × (Fin n → ℝ)) × Ω =>
      physicalBridgeMeshProduct W A a s y p.1.1 p.1.2 p.2) := by
  apply Finset.measurable_prod
  intro i _
  let v (p : (ℝ × (Fin n → ℝ)) × Ω) := p.1.2 i
  have hv : Measurable v := (measurable_pi_apply _).comp measurable_fst.snd
  exact hA.comp (hv.prodMk ((measurable_bridge_endpoint_time W a s y).comp
    ((measurable_fst.fst.prodMk hv).prodMk measurable_snd)))

private noncomputable def physicalBridgeMeshExpectation {n : ℕ} (A : ℝ × ℝ → ℝ)
    (a s y x : ℝ) (t : Fin n → ℝ) : ℝ :=
  ∫ ω, physicalBridgeMeshProduct W A a s y x t ω ∂μ

private theorem measurable_physicalBridgeMeshExpectation {n : ℕ}
    {A : ℝ × ℝ → ℝ} (hA : Measurable A) (a s y : ℝ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) =>
      physicalBridgeMeshExpectation W A a s y p.1 p.2) :=
  (measurable_physicalBridgeMeshProduct W hA a s y).stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure μ] in
private theorem abs_physicalBridgeMeshProduct_le {n : ℕ} {A : ℝ × ℝ → ℝ} {b : ℝ → ℝ}
    {a s y x : ℝ} {t : Fin n → ℝ}
    (h : ∀ r ∈ Ioo a s, ∀ z, |A (r, z)| ≤ b r)
    (ht : t ∈ physicalBridgeOrderedMesh n a s) (ω : Ω) :
    |physicalBridgeMeshProduct W A a s y x t ω| ≤ ∏ i, |b (t i)| := by
  rw [physicalBridgeMeshProduct, Finset.abs_prod]
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _)
    (fun i _ => (h (t i) (ht.1 i) _).trans (le_abs_self _))

private theorem abs_physicalBridgeMeshExpectation_le {n : ℕ} {A : ℝ × ℝ → ℝ}
    (hA : Measurable A) {b : ℝ → ℝ} {a s y x : ℝ} {t : Fin n → ℝ}
    (h : ∀ r ∈ Ioo a s, ∀ z, |A (r, z)| ≤ b r)
    (ht : t ∈ physicalBridgeOrderedMesh n a s) :
    |physicalBridgeMeshExpectation W A a s y x t| ≤ ∏ i, |b (t i)| := by
  have hm : Measurable (physicalBridgeMeshProduct W A a s y x t) := by
    change Measurable ((fun p : (ℝ × (Fin n → ℝ)) × Ω =>
      physicalBridgeMeshProduct W A a s y p.1.1 p.1.2 p.2) ∘ (fun ω : Ω => ((x, t), ω)))
    exact (measurable_physicalBridgeMeshProduct W hA a s y).comp
      (measurable_const.prodMk measurable_id)
  have hb := abs_physicalBridgeMeshProduct_le W (y := y) (x := x) h ht
  have hi : Integrable (physicalBridgeMeshProduct W A a s y x t) μ :=
    (integrable_const _).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
  exact abs_integral_le_integral_abs.trans (by
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono hi.abs (integrable_const _) hb)

omit [IsProbabilityMeasure μ] in
private theorem physicalBridgeMeshExpectation_snoc {n : ℕ} {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {b : ℝ → ℝ} {a s y x r : ℝ} {t : Fin n → ℝ}
    (hb : ∀ u ∈ Ioo a s, ∀ z, |A (u, z)| ≤ b u)
    (hr : r ∈ Ioo a s) (ht : t ∈ physicalBridgeOrderedMesh n a r) :
    physicalBridgeMeshExpectation W A a s y x (Fin.snoc t r) =
      ∫ z, A (r, z) * physicalBridgeMeshExpectation W A a r y z t
        ∂heatPointMassBridgeMarginal (s - r) (r - a) x y := by
  let p : Fin (n + 1) → ℝ := Fin.snoc t r
  let u : Fin (n + 2) → ℝ := Fin.snoc p s
  let d (i : Fin (n + 2)) := u i - a
  have hm : StrictMono u := ((snoc_mem_physicalBridgeOrderedMesh_iff.mpr
    ⟨show s ∈ Ioo a (s + 1) from ⟨hr.1.trans hr.2, by linarith⟩,
      snoc_mem_physicalBridgeOrderedMesh_iff.mpr ⟨hr, ht⟩⟩)).2
  have hmon : Monotone d := fun i j hij => sub_le_sub_right (hm.monotone hij) a
  have hpos (i : Fin (n + 2)) : 0 < d i := by
    have hh := (snoc_mem_physicalBridgeOrderedMesh_iff.mpr
      ⟨show s ∈ Ioo a (s + 1) from ⟨hr.1.trans hr.2, by linarith⟩,
        snoc_mem_physicalBridgeOrderedMesh_iff.mpr ⟨hr, ht⟩⟩).1 i
    exact sub_pos.mpr hh.1
  have hend : d (Fin.last n).castSucc < d (Fin.last (n + 1)) :=
    sub_lt_sub_right (hm (Fin.castSucc_lt_last (Fin.last n))) a
  let f (w : Fin (n + 1) → ℝ) := ∏ i, A (p i, w i)
  have hf : Measurable f := Finset.measurable_prod _ fun i _ =>
    hA.comp (measurable_const.prodMk (measurable_pi_apply i))
  have hF (w : Fin (n + 1) → ℝ) : |f w| ≤ ∏ i, |b (p i)| := by
    rw [show f w = ∏ i, A (p i, w i) from rfl, Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ =>
      (hb _ (snoc_mem_physicalBridgeOrderedMesh_iff.mpr ⟨hr, ht⟩ |>.1 i) _).trans (le_abs_self _))
  have h := integral_physicalBridgePath_mesh_succ W a y x d hmon hpos hend hf hF
  have h₁ : a + d (Fin.last (n + 1)) = s := by simp [d, u, p]
  have h₂ : a + d (Fin.last n).castSucc = r := by simp [d, u, p]
  have h₃ (i : Fin (n + 1)) : a + d i.castSucc = p i := by simp [d, u, p]
  simp only [h₁, h₂, h₃, f, p, Fin.snoc_castSucc] at h
  rw [show d (Fin.last (n + 1)) - d (Fin.last n).castSucc = s - r by simp [d, u, p],
    show d (Fin.last n).castSucc = r - a by simp [d, u, p]] at h
  change _ = _ at h ⊢
  unfold physicalBridgeMeshExpectation physicalBridgeMeshProduct
  rw [h]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring

/-- Integrating the actual finite-dimensional Brownian bridge product
over the open time simplex gives the ordered Gaussian insertion. -/
theorem integral_physicalBridgeMeshExpectation_eq_bridgeTerm
    {A : ℝ × ℝ → ℝ} (hA : Measurable A) {b : ℝ → ℝ} {a s : ℝ}
    (hb : IntegrableOn b (Ioo a s))
    (h : ∀ r ∈ Ioo a s, ∀ z, |A (r, z)| ≤ b r) (n : ℕ) (y x : ℝ) :
    (∫ t in physicalBridgeOrderedMesh n a s, physicalBridgeMeshExpectation W A a s y x t) =
      pointMassHeatBridgeTerm A a y n s x := by
  induction n generalizing s x with
  | zero =>
    have he : physicalBridgeOrderedMesh 0 a s = univ := by
      ext t
      simp only [physicalBridgeOrderedMesh, mem_univ, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp only [he, physicalBridgeMeshExpectation, physicalBridgeMeshProduct,
      Finset.univ_eq_empty, Finset.prod_empty, integral_const, measureReal_univ_eq_one,
      one_smul, pointMassHeatBridgeTerm]
    rw [MeasureTheory.volume_pi, measureReal_def, Measure.restrict_univ, Measure.pi_empty_univ]
    simp
  | succ n ih =>
    have hm : Measurable (physicalBridgeMeshExpectation W A a s y x : (Fin (n + 1) → ℝ) → ℝ) := by
      change Measurable ((fun p : ℝ × (Fin (n + 1) → ℝ) =>
        physicalBridgeMeshExpectation W A a s y p.1 p.2) ∘
        (fun t : Fin (n + 1) → ℝ => (x, t)))
      exact (measurable_physicalBridgeMeshExpectation W hA a s y).comp
        (measurable_const.prodMk measurable_id)
    have hi := integrableOn_physicalBridgeOrderedMesh_of_bound hm hb
      (fun t ht => abs_physicalBridgeMeshExpectation_le W hA h ht)
    rw [integral_physicalBridgeOrderedMesh_succ hi, pointMassHeatBridgeTerm]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    let ν := heatPointMassBridgeMarginal (s - r) (r - a) x y
    let ρ := (volume : Measure (Fin n → ℝ)).restrict (physicalBridgeOrderedMesh n a r)
    let H (p : (Fin n → ℝ) × ℝ) := A (r, p.2) * physicalBridgeMeshExpectation W A a r y p.2 p.1
    have hmH : Measurable H := (hA.comp (measurable_const.prodMk measurable_snd)).mul
      ((measurable_physicalBridgeMeshExpectation W hA a r y).comp (measurable_snd.prodMk measurable_fst))
    letI := isProbabilityMeasure_heatPointMassBridgeMarginal (sub_pos.mpr hr.2) (sub_pos.mpr hr.1) x y
    have hb' := hb.mono_set (Ioo_subset_Ioo_right hr.2.le)
    have h' (t : ℝ) (ht : t ∈ Ioo a r) (z : ℝ) : |A (t, z)| ≤ b t := h t ⟨ht.1, ht.2.trans hr.2⟩ z
    have hD : Integrable (fun t : Fin n → ℝ => ∏ i, |b (t i)|) ρ := by
      have hI : Integrable (fun t : Fin n → ℝ => ∏ i, (Ioo a r).indicator (fun z => |b z|) (t i)) :=
        Integrable.fin_nat_prod (fun _ => (integrable_indicator_iff measurableSet_Ioo).mpr hb'.abs)
      exact hI.integrableOn.congr
        ((ae_restrict_mem (measurableSet_physicalBridgeOrderedMesh n a r)).mono fun t ht => by
          have hh : ∀ i, t i ∈ Ioo a r := ht.1
          simp only [indicator_of_mem (hh _)])
    have hI : Integrable H (ρ.prod ν) :=
      (hD.mul_prod (integrable_const |b r|)).mono' hmH.aestronglyMeasurable
        ((Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (measurableSet_physicalBridgeOrderedMesh n a r))).mono fun p hp => by
          rw [Real.norm_eq_abs]
          change |A (r, p.2) * physicalBridgeMeshExpectation W A a r y p.2 p.1| ≤ _
          rw [abs_mul, mul_comm (∏ i, |b (p.1 i)|)]
          exact mul_le_mul ((h r hr _).trans (le_abs_self _))
            (abs_physicalBridgeMeshExpectation_le W hA h' hp) (abs_nonneg _) (abs_nonneg _))
    calc
      _ = ∫ p, ∫ z, H (p, z) ∂ν ∂ρ :=
        setIntegral_congr_fun (measurableSet_physicalBridgeOrderedMesh _ _ _)
          (fun t ht => physicalBridgeMeshExpectation_snoc W hA h hr ht)
      _ = ∫ z, ∫ p, H (p, z) ∂ρ ∂ν := integral_integral_swap hI
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          simp only [H, integral_const_mul]
          rw [show (∫ p, physicalBridgeMeshExpectation W A a r y z p ∂ρ) =
            pointMassHeatBridgeTerm A a y n r z from ih hb' h' z]

/-- The actual Brownian bridge realizes the exact ordered moments for
every measurable coefficient dominated by an integrable function of
physical time. This includes the finite absorption potential at zero. -/
theorem heatBridgeOrderedMoments_physicalBridgePath {A : ℝ × ℝ → ℝ} (hA : Measurable A)
    {b : ℝ → ℝ} {a s : ℝ} (has : a < s)
    (hb : IntegrableOn b (Ioo a s))
    (h : ∀ r ∈ Ioo a s, ∀ z, |A (r, z)| ≤ b r) (y x : ℝ) :
    HeatBridgeOrderedMoments μ (physicalBridgePath W a s y x) A a s y x := by
  let f (p : Ω × ℝ) := A (p.2, physicalBridgePath W a s y x p.1 p.2)
  have hmf : Measurable f := hA.comp (measurable_snd.prodMk (measurable_physicalBridgePath W a s y x))
  have hm (ω : Ω) : Measurable (fun r => f (ω, r)) :=
    hmf.comp (measurable_const.prodMk measurable_id)
  have hI (ω : Ω) : IntegrableOn (fun r => f (ω, r)) (Ioo a s) :=
    hb.abs.mono' (hm ω).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
      rw [Real.norm_eq_abs]
      exact (h r hr _).trans (le_abs_self _))
  have he (ω : Ω) :
      (∫ r in a..s, A (r, physicalBridgePath W a s y x ω r)) = ∫ r in Ioo a s, f (ω, r) := by
    rw [intervalIntegral.integral_of_le has.le, integral_Ioc_eq_integral_Ioo]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [he]
    exact hmf.stronglyMeasurable.integral_prod_right'.measurable
  · refine ⟨∫ r in Ioo a s, |b r|, fun ω => ?_⟩
    rw [he]
    exact (abs_integral_le_integral_abs).trans (setIntegral_mono_on (hI ω).abs hb.abs
      measurableSet_Ioo (fun r hr => (h r hr _).trans (le_abs_self _)))
  · intro n
    simp_rw [he, ← integral_physicalBridgeOrderedMesh_prod (hm _) has.le (hI _) n]
    let S := physicalBridgeOrderedMesh n a s
    let ρ := (volume : Measure (Fin n → ℝ)).restrict S
    let Z (p : (Fin n → ℝ) × Ω) :=
      physicalBridgeMeshProduct W A a s y x p.1 p.2
    have hmZ : Measurable Z := (measurable_physicalBridgeMeshProduct W hA a s y).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hD : Integrable (fun t : Fin n → ℝ => ∏ i, |b (t i)|) ρ := by
      have hP : Integrable (fun t : Fin n → ℝ => ∏ i, (Ioo a s).indicator (fun r => |b r|) (t i)) :=
        Integrable.fin_nat_prod (fun _ => (integrable_indicator_iff measurableSet_Ioo).mpr hb.abs)
      exact hP.integrableOn.congr ((ae_restrict_mem (measurableSet_physicalBridgeOrderedMesh n a s)).mono
        fun t ht => by
          have hh : ∀ i, t i ∈ Ioo a s := ht.1
          simp only [indicator_of_mem (hh _)])
    have hi : Integrable Z (ρ.prod μ) :=
      (hD.mul_prod (integrable_const (1 : ℝ))).mono' hmZ.aestronglyMeasurable
        ((Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (measurableSet_physicalBridgeOrderedMesh n a s))).mono fun p hp => by
          rw [Real.norm_eq_abs]
          simpa only [mul_one] using abs_physicalBridgeMeshProduct_le W
            (y := y) (x := x) h hp p.2)
    calc
      _ = ∫ t, ∫ ω, Z (t, ω) ∂μ ∂ρ :=
        (integral_integral_swap hi).symm
      _ = _ := integral_physicalBridgeMeshExpectation_eq_bridgeTerm W hA hb h n y x

end SBM
