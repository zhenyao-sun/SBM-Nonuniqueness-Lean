import SBM.WalshIdentification
import SBM.SpatialNoiseOperator
import SBM.RationalSpatialL2

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Only rational spatial intervals are needed in the elementary
pairing criterion. For a fixed time slab and past event, the pairing
is a continuous linear functional of the deterministic spatial weight. -/
theorem WhiteNoise.eq_walshIntegral_of_rational_pairings (W : WhiteNoise F)
    (g : PredictableL2 F) (X : Lp ℝ 2 P)
    (hEnergy : ‖X‖ ^ 2 = ‖g.squareIntegrable.toLp g.val‖ ^ 2)
    (hCross : ∀ k {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
      (A : Set Ω) (hA : MeasurableSet[F.filtration s] A),
      let e := PredictableL2.elementary (rationalSpatialRectangle k s t hs hst) A hA
      ⟪X, W.walshIntegral.integral e⟫_ℝ =
        ⟪g.squareIntegrable.toLp g.val, e.squareIntegrable.toLp e.val⟫_ℝ) :
    X = W.walshIntegral.integral g := by
  apply W.eq_walshIntegral_of_elementary_pairings g X hEnergy
  intro r A hA
  let Y := W.walshIntegral.integral g
  let D := X - Y
  let hAD : MemLp (A.indicator (D : Ω → ℝ)) 2 P := (Lp.memLp D).indicator (F.filtration.le _ A hA)
  let U := hAD.toLp (A.indicator (D : Ω → ℝ))
  let L := (innerSL ℝ U).comp (W.spatialNoiseOperator r.nonneg_start r.start_le_stop)
  have hPair (q : Rectangle) (hs : q.start = r.start) (ht : q.stop = r.stop) :
      L (indicatorConstLp 2 q.measurable_spatial q.finite_spatial.ne (1 : ℝ)) =
        inner ℝ D (W.walshIntegral.integral (PredictableL2.elementary q A (hs.symm ▸ hA))) := by
    let w : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 q.measurable_spatial q.finite_spatial.ne 1
    have hN := W.spatialNoiseOperator_ae_eq_value q
    have hN' : (W.spatialNoiseOperator r.nonneg_start r.start_le_stop w : Ω → ℝ) =ᵐ[P] W.value q := by
      simpa only [w, hs, ht] using hN
    have hE := W.walshIntegral.integral_elementary q A (hs.symm ▸ hA)
    change ⟪U, W.spatialNoiseOperator r.nonneg_start r.start_le_stop w⟫_ℝ = _
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hAD.coeFn_toLp, hN', hE] with ω hU hN hE
    rw [hU, hN, hE]
    rw [RCLike.inner_apply, RCLike.inner_apply]
    by_cases hω : ω ∈ A <;> simp [hω]
  let K := Submodule.span ℝ (range fun x : ℚ × ℚ => rationalIocL2 x.1 x.2)
  have hK : K ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨k, hk⟩ := surjective_rationalSpatialEndpoints (a, b)
    let q := rationalSpatialRectangle k r.start r.stop r.nonneg_start r.start_le_stop
    have hW : rationalIocL2 a b = indicatorConstLp 2 q.measurable_spatial q.finite_spatial.ne 1 := by
      apply Lp.ext
      have h₁ : (rationalIocL2 a b : ℝ → ℝ) =ᵐ[volume] (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ => 1) :=
        indicatorConstLp_coeFn
      have h₂ : (indicatorConstLp 2 q.measurable_spatial q.finite_spatial.ne (1 : ℝ) : ℝ → ℝ) =ᵐ[volume]
          q.spatial.indicator (fun _ => 1) := indicatorConstLp_coeFn
      have hReg : q.spatial = Ioc (a : ℝ) (b : ℝ) := by simp only [q, rationalSpatialRectangle, hk]
      have he : (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ => (1 : ℝ)) = q.spatial.indicator (fun _ => 1) :=
        congrArg (fun s : Set ℝ => s.indicator (fun _ => (1 : ℝ))) hReg.symm
      exact h₁.trans ((Filter.EventuallyEq.of_eq he).trans h₂.symm)
    change L (rationalIocL2 a b) = 0
    rw [hW, hPair q rfl rfl, inner_sub_left, W.inner_walshIntegral]
    exact sub_eq_zero.mpr (hCross k r.nonneg_start r.start_le_stop A hA)
  have hClosed : IsClosed (LinearMap.ker L.toLinearMap : Set (Lp ℝ 2 (volume : Measure ℝ))) :=
    isClosed_eq L.continuous continuous_const
  have hAll : K.topologicalClosure ≤ LinearMap.ker L.toLinearMap :=
    closure_minimal hK hClosed
  rw [rationalIocL2_span_closure_eq_top] at hAll
  have h₀ : L (indicatorConstLp 2 r.measurable_spatial r.finite_spatial.ne (1 : ℝ)) = 0 :=
    hAll (show indicatorConstLp 2 r.measurable_spatial r.finite_spatial.ne (1 : ℝ) ∈
      (⊤ : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))) from Submodule.mem_top)
  rw [hPair r rfl rfl, inner_sub_left, W.inner_walshIntegral] at h₀
  exact sub_eq_zero.mp h₀

end SBM
