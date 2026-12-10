import SBM.FrozenScalarLaplace
import SBM.FrozenWalshCombination
import SBM.CriticalWeightedLaplaceVariation

open MeasureTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 2800000 in
/-- Apply the scalar exponential identity to a nonnegative perturbation
of the absorption pairing by the gap pairing. The two martingales
share the original noise, so the coefficient of the linear term is
the exact mixed bracket. -/
theorem WhiteNoise.expected_frozen_pair_exp_neg (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (J K : PredictableL2 F) (X Y b α β γ : ℝ → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable[F.filtration (a + t)] (X t))
    (hY : ∀ t ∈ Icc 0 T, Measurable[F.filtration (a + t)] (Y t))
    (hX₀ : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ X t ω)
    (hY₀ : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ Y t ω)
    (hbm : Measurable (uncurry b)) (hαm : Measurable (uncurry α))
    (hβm : Measurable (uncurry β)) (hγm : Measurable (uncurry γ))
    (hbI : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hαI : Integrable (fun z : Ω × ℝ => α z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hβI : Integrable (fun z : Ω × ℝ => β z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hγI : Integrable (fun z : Ω × ℝ => γ z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hXe : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      X t ω = X 0 ω + (W.walshProcess J (a + t) ω - W.walshProcess J a ω) +
        ∫ s in Ioc 0 t, b s ω)
    (hYe : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      Y t ω = Y 0 ω + (W.walshProcess K (a + t) ω - W.walshProcess K a ω))
    (hα : ∀ t ∈ Icc 0 T,
      (fun ω => J.crossEnergy J (a + t) ω - J.crossEnergy J a ω) =ᵐ[P]
        fun ω => ∫ s in Ioc 0 t, α s ω)
    (hβ : ∀ t ∈ Icc 0 T,
      (fun ω => K.crossEnergy K (a + t) ω - K.crossEnergy K a ω) =ᵐ[P]
        fun ω => ∫ s in Ioc 0 t, β s ω)
    (hγ : ∀ t ∈ Icc 0 T,
      (fun ω => J.crossEnergy K (a + t) ω - J.crossEnergy K a ω) =ᵐ[P]
        fun ω => ∫ s in Ioc 0 t, γ s ω)
    {θ : ℝ} (hθ : 0 ≤ θ) {C : ℝ} (hC : 0 ≤ C)
    (E : ℝ → Ω → ℝ)
    (hE : Adapted (reindexFiltration F.filtration (frozenSlabTime a T) (monotone_frozenSlabTime a T)) E)
    (hEc : ∀ ω, Continuous (fun t => E t ω))
    (hInit : ∀ᵐ ω ∂P, |X 0 ω + θ * Y 0 ω| ≤ C ∧ E 0 ω ≤ C)
    (hCap : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      |b s ω| ≤ E s ω ∧ α s ω + 2 * θ * γ s ω + θ ^ 2 * β s ω ∈ Icc 0 (E s ω)) :
    (∫ ω, Real.exp (-(X T ω + θ * Y T ω)) ∂P) =
      (∫ ω, Real.exp (-(X 0 ω + θ * Y 0 ω)) ∂P) +
        ∫ s in Ioc 0 T, ∫ ω, Real.exp (-(X s ω + θ * Y s ω)) *
          (α s ω / 2 - b s ω + θ * γ s ω + θ ^ 2 * (β s ω / 2)) ∂P := by
  let V (s : ℝ) (ω : Ω) := α s ω + 2 * θ * γ s ω + θ ^ 2 * β s ω
  let Z (s : ℝ) (ω : Ω) := X s ω + θ * Y s ω
  let L := J.addScaled K θ
  have hZ (s : ℝ) (hs : s ∈ Icc 0 T) : Measurable[F.filtration (a + s)] (Z s) :=
    (hX s hs).add ((hY s hs).const_mul _)
  have hZ₀ (s : ℝ) (hs : s ∈ Icc 0 T) : ∀ᵐ ω ∂P, 0 ≤ Z s ω := by
    filter_upwards [hX₀ s hs, hY₀ s hs] with ω hx hy
    exact add_nonneg hx (mul_nonneg hθ hy)
  have hVm : Measurable (uncurry V) := (hαm.add (hγm.const_mul _)).add (hβm.const_mul _)
  have hVI : Integrable (fun z : Ω × ℝ => V z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))) :=
    (hαI.add (hγI.const_mul _)).add (hβI.const_mul _)
  have hZe (s : ℝ) (hs : s ∈ Icc 0 T) : ∀ᵐ ω ∂P,
      Z s ω = Z 0 ω + (W.walshProcess L (a + s) ω - W.walshProcess L a ω) +
        ∫ r in Ioc 0 s, b r ω := by
    filter_upwards [hXe s hs, hYe s hs, W.walshProcess_add_scaled J K θ (a + s),
      W.walshProcess_add_scaled J K θ a] with ω hx hy hLs hLa
    change W.walshProcess L (a + s) ω =
      W.walshProcess J (a + s) ω + θ * W.walshProcess K (a + s) ω at hLs
    change W.walshProcess L a ω = W.walshProcess J a ω + θ * W.walshProcess K a ω at hLa
    rw [hLs, hLa]
    unfold Z
    rw [hx, hy]
    ring
  have hαSlice : ∀ᵐ ω ∂P, IntegrableOn (fun r => α r ω) (Ioc 0 T) := hαI.prod_right_ae
  have hβSlice : ∀ᵐ ω ∂P, IntegrableOn (fun r => β r ω) (Ioc 0 T) := hβI.prod_right_ae
  have hγSlice : ∀ᵐ ω ∂P, IntegrableOn (fun r => γ r ω) (Ioc 0 T) := hγI.prod_right_ae
  have hVE (s : ℝ) (hs : s ∈ Icc 0 T) :
      (fun ω => L.crossEnergy L (a + s) ω - L.crossEnergy L a ω) =ᵐ[P]
        fun ω => ∫ r in Ioc 0 s, V r ω := by
    filter_upwards [hα s hs, hβ s hs, hγ s hs, J.crossEnergy_addScaled K θ (a + s),
      J.crossEnergy_addScaled K θ a, hαSlice, hβSlice, hγSlice] with
      ω hαe hβe hγe hsE haE hiα hiβ hiγ
    have hsub : Ioc (0 : ℝ) s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hs.2
    have hiα' := hiα.mono_set hsub
    have hiβ' := hiβ.mono_set hsub
    have hiγ' := hiγ.mono_set hsub
    change L.crossEnergy L (a + s) ω =
      J.crossEnergy J (a + s) ω + 2 * θ * J.crossEnergy K (a + s) ω +
        θ ^ 2 * K.crossEnergy K (a + s) ω at hsE
    change L.crossEnergy L a ω = J.crossEnergy J a ω + 2 * θ * J.crossEnergy K a ω +
      θ ^ 2 * K.crossEnergy K a ω at haE
    change L.crossEnergy L (a + s) ω - L.crossEnergy L a ω = _
    change J.crossEnergy J (a + s) ω - J.crossEnergy J a ω = _ at hαe
    change K.crossEnergy K (a + s) ω - K.crossEnergy K a ω = _ at hβe
    change J.crossEnergy K (a + s) ω - J.crossEnergy K a ω = _ at hγe
    rw [hsE, haE, show (∫ r in Ioc (0 : ℝ) s, V r ω) =
      (∫ r in Ioc (0 : ℝ) s, α r ω) + (2 * θ) * (∫ r in Ioc (0 : ℝ) s, γ r ω) +
      θ ^ 2 * (∫ r in Ioc (0 : ℝ) s, β r ω) from by
        unfold V
        have hAdd := integral_add (hiα'.add (hiγ'.const_mul (2 * θ))) (hiβ'.const_mul (θ ^ 2))
        simp only [Pi.add_apply] at hAdd
        rw [hAdd, integral_add hiα' (hiγ'.const_mul (2 * θ)), integral_const_mul, integral_const_mul]]
    linear_combination hαe + (2 * θ) * hγe + θ ^ 2 * hβe
  have hExp := W.expected_frozen_exp_neg ha hT hC L Z E b V hZ hE hEc hInit hZ₀
    hbm hVm hbI hVI hCap hZe hVE
  simpa only [Z, V, show ∀ w x y z : ℝ,
    (w + 2 * θ * y + θ ^ 2 * z) / 2 - x = w / 2 - x + θ * y + θ ^ 2 * (z / 2) by
      intro w x y z; ring] using hExp

end SBM
