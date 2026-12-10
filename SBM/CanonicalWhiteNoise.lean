import SBM.GaussianNoiseClipping

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped Topology

namespace SBM

/-- The canonical Gaussian rectangle law has independent future increments
even in the right-continuous completed filtration. -/
theorem indep_gaussianNoiseBasis_future {ι : Type*} [Fintype ι] (t : ℝ)
    (R : ι → Rectangle) (hR : ∀ i, t ≤ (R i).start) :
    Indep (gaussianNoiseBasis.filtration t) (rectangleInformation R) gaussianNoiseMeasure := by
  classical
  let s (n : ℕ) := t + (1 / 2 : ℝ) ^ n
  have hspos (n : ℕ) : t < s n := lt_add_of_pos_right _ (by positivity)
  have hanti : Antitone s := by
    intro m n hmn
    exact add_le_add_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) _
  let G (p : ℕ × ι) := (R p.2).after (s p.1)
  let info (I : Finset (ℕ × ι)) : MeasurableSpace GaussianNoiseSample :=
    rectangleInformation (fun p : I => G p.1)
  have hinfo_le (I : Finset (ℕ × ι)) :
      info I ≤ (inferInstance : MeasurableSpace GaussianNoiseSample) :=
    (rectangleInformation_le (fun p : I => G p.1)).trans le_eventuallyMeasurableSpace
  have hinfo_mono : Monotone info := by
    intro I J hIJ
    exact rectangleInformation_reindex_le (fun p : J => G p.1) (fun p : I => ⟨p.1, hIJ p.2⟩)
  have hfin (I : Finset (ℕ × ι)) :
      Indep (info I) (gaussianNoiseBasis.filtration t) gaussianNoiseMeasure := by
    let n := I.sup Prod.fst
    have hstart (p : I) : s n ≤ (G p.1).start :=
      (hanti (Finset.le_sup (f := Prod.fst) p.2)).trans (le_max_right _ _)
    exact (indep_of_indep_of_le_left (indep_gaussianRectangleCompletePast_future (s n)
      (fun p : I => G p.1) hstart) (gaussianNoiseBasis_filtration_le t (s n) (hspos n))).symm
  have hindep : Indep (gaussianNoiseBasis.filtration t) (⨆ I, info I) gaussianNoiseMeasure :=
    (indep_iSup_of_monotone (μ := gaussianNoiseMeasure) hfin hinfo_le
      (gaussianNoiseBasis.filtration.le t) hinfo_mono).symm
  have heval (n : ℕ) (j : ι) :
      Measurable[(⨆ I, info I)] (fun (ω : GaussianNoiseSample) => ω (G (n, j))) := by
    let I : Finset (ℕ × ι) := {(n, j)}
    let k : I := ⟨(n, j), Finset.mem_singleton_self _⟩
    have hI : Measurable[info I] (fun (ω : GaussianNoiseSample) (p : I) => ω (G p.1)) :=
      Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply k).comp hI).mono (le_iSup info I) le_rfl
  let X (ω : GaussianNoiseSample) (j : ι) := liminf (fun n => ω (G (n, j))) atTop
  have hXm : Measurable[(⨆ I, info I)] X := by
    letI : MeasurableSpace GaussianNoiseSample := ⨆ I, info I
    exact measurable_pi_lambda _ (fun j => Measurable.liminf (fun n => heval n j))
  have hX : X =ᵐ[gaussianNoiseMeasure] (fun ω j => ω (R j)) := by
    have htj : ∀ᵐ ω ∂gaussianNoiseMeasure, ∀ j : ι, Tendsto (fun n => ω (G (n, j)))
        atTop (𝓝 (ω (R j))) :=
      ae_all_iff.mpr fun j => ae_tendsto_gaussianNoise_after (R j) (hR j)
    filter_upwards [htj] with ω hω
    exact funext fun j => (hω j).liminf_eq
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨C, hCm, rfl⟩ := measurableSet_comap.mp hB
  have hBC : (fun (ω : GaussianNoiseSample) j => ω (R j)) ⁻¹' C =ᵐ[gaussianNoiseMeasure] X ⁻¹' C :=
    hX.symm.preimage C
  have hAB : gaussianNoiseMeasure (A ∩ (fun ω j => ω (R j)) ⁻¹' C) =
      gaussianNoiseMeasure (A ∩ X ⁻¹' C) :=
    measure_congr ((EventuallyEq.refl _ A).inter hBC)
  have hBMeasure : gaussianNoiseMeasure ((fun ω j => ω (R j)) ⁻¹' C) =
      gaussianNoiseMeasure (X ⁻¹' C) := measure_congr hBC
  calc
    _ = gaussianNoiseMeasure (A ∩ X ⁻¹' C) := hAB
    _ = gaussianNoiseMeasure A * gaussianNoiseMeasure (X ⁻¹' C) :=
      (Indep_iff _ _ _).mp hindep A (X ⁻¹' C) hA (hXm hCm)
    _ = _ := congrArg (fun m => gaussianNoiseMeasure A * m) hBMeasure.symm

/-- The canonical rectangle coordinates on their completed, right-continuous
natural filtration form white noise with positive-time Lebesgue intensity. -/
noncomputable def canonicalWhiteNoise : WhiteNoise gaussianNoiseBasis where
  value := fun r ω => ω r
  adapted := fun r => measurable_gaussianNoiseBasis_eval r.stop r le_rfl
  gaussian := map_gaussianNoiseMeasure_sum
  independentFuture := fun t _ _ R hR => indep_gaussianNoiseBasis_future t R hR

end SBM
