import SBM.FinitePointSourceKilledHeatKernel

open MeasureTheory Set

namespace SBM

/-- Express a space-time section in coordinates with origin `(τ, c)`. -/
def heatCoordinateShift (τ c : ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => g (p.1 + τ, p.2 + c)

theorem measurable_heatCoordinateShift {g : ℝ × ℝ → ℝ} (hg : Measurable g) (τ c : ℝ) :
    Measurable (heatCoordinateShift τ c g) :=
  hg.comp ((measurable_fst.add_const τ).prodMk (measurable_snd.add_const c))

theorem heatFlow_spatial_shift (f : ℝ → ℝ) (c t x : ℝ) :
    heatFlow (fun y => f (y + c)) t x = heatFlow f t (x + c) := by
  by_cases ht : 0 < t
  · simp only [heatFlow, if_pos ht]
    calc
      _ = ∫ y, heatKernel t (x + c - (y + c)) * f (y + c) := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          dsimp only
          rw [show x + c - (y + c) = x - y by ring]
      _ = _ := integral_add_right_eq_self (fun y => heatKernel t (x + c - y) * f y) c
  · simp [heatFlow, ht]

theorem heatDuhamel_coordinate_shift (g : ℝ × ℝ → ℝ) (τ c a s x : ℝ) :
    heatDuhamel (heatCoordinateShift τ c g) a s x =
      heatDuhamel g (a + τ) (s + τ) (x + c) := by
  by_cases hs : a ≤ s
  · have hs' : a + τ ≤ s + τ := add_le_add_right hs τ
    rw [heatDuhamel, heatDuhamel, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs',
      ← intervalIntegral.integral_comp_add_right _ τ]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [show s + τ - (r + τ) = s - r by ring]
    exact heatFlow_spatial_shift (fun y => g (r + τ, y)) c (s - r) x
  · rw [heatDuhamel, heatDuhamel, Ioo_eq_empty (not_lt_of_ge (le_of_not_ge hs)),
      Ioo_eq_empty (by linarith : ¬ a + τ < s + τ)]
    simp

theorem pointMassHeatTerm_coordinate_shift (A : ℝ × ℝ → ℝ) (τ c a y : ℝ)
    (n : ℕ) (s x : ℝ) :
    pointMassHeatTerm (heatCoordinateShift τ c A) a y n s x =
      pointMassHeatTerm A (a + τ) (y + c) n (s + τ) (x + c) := by
  induction n generalizing s x with
  | zero =>
    simp only [pointMassHeatTerm]
    rw [show s + τ - (a + τ) = s - a by ring, show x + c - (y + c) = x - y by ring]
  | succ n ih =>
    simp only [pointMassHeatTerm]
    simp_rw [ih]
    exact heatDuhamel_coordinate_shift
      (fun p => A p * pointMassHeatTerm A (a + τ) (y + c) n p.1 p.2) τ c a s x

theorem pointMassHeatSeries_coordinate_shift (A : ℝ × ℝ → ℝ) (τ c a y s x : ℝ) :
    pointMassHeatSeries (heatCoordinateShift τ c A) a y s x =
      pointMassHeatSeries A (a + τ) (y + c) (s + τ) (x + c) := by
  unfold pointMassHeatSeries
  exact tsum_congr fun n => pointMassHeatTerm_coordinate_shift A τ c a y n s x

/-- The physical kernel is covariant under simultaneous translations of
the slab, the two endpoints, and the killing potential. -/
theorem finitePointSourceKilledHeatKernel_coordinate_shift
    (V : ℝ × ℝ → ℝ) (τ c a s y x : ℝ) :
    finitePointSourceKilledHeatKernel (heatCoordinateShift τ c V) a s y x =
      finitePointSourceKilledHeatKernel V (a + τ) (s + τ) (y + c) (x + c) := by
  exact pointMassHeatSeries_coordinate_shift (-V) τ c a y s x

/-- A translation preserves the Gaussian regularization and its mild
quadratic-absorption equation. -/
theorem IsRegularizedPointSource.spatial_shift {q ε y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε y u) (c : ℝ) :
    IsRegularizedPointSource q ε (y - c) (heatCoordinateShift 0 c u) := by
  refine ⟨measurable_heatCoordinateShift hu.1 0 c, fun s hs x => ?_⟩
  obtain ⟨h₀, hB, hM⟩ := hu.2 s hs (x + c)
  have hcoord : x + c - y = x - (y - c) := by ring
  refine ⟨by simpa [heatCoordinateShift] using h₀,
    by simpa [heatCoordinateShift, hcoord] using hB, ?_⟩
  have hF : (fun z : ℝ => q * heatKernel ε (z - (y - c))) =
      fun z => q * heatKernel ε (z + c - y) := by
    funext z
    rw [show z - (y - c) = z + c - y by ring]
  have hh := heatDuhamel_coordinate_shift (fun p => u p ^ 2) 0 c 0 s x
  rw [show heatCoordinateShift 0 c u (s, x) = u (s, x + c) by
    simp [heatCoordinateShift]]
  rw [quadraticAbsorptionMap, hF, heatFlow_spatial_shift (fun z => q * heatKernel ε (z - y))]
  have he : (fun p => heatCoordinateShift 0 c u p ^ 2) =
      heatCoordinateShift 0 c (fun p => u p ^ 2) := rfl
  rw [he, hh]
  simpa [quadraticAbsorptionMap] using hM

/-- The actual point-source limit transforms with its atom under space
translation, including the uniform Gaussian regularization limit. -/
theorem IsPointSourceLimit.spatial_shift {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (c : ℝ) :
    IsPointSourceLimit q (y - c) (heatCoordinateShift 0 c u) := by
  refine ⟨measurable_heatCoordinateShift hu.1 0 c, ?_, ?_⟩
  · intro s hs x
    simpa [heatCoordinateShift, show x + c - y = x - (y - c) by ring] using hu.2.1 s hs (x + c)
  · intro s hs e he
    obtain ⟨η, hη, hconv⟩ := hu.2.2 s hs e he
    refine ⟨η, hη, ?_⟩
    intro ε v hε hlt hv x
    have hv' : IsRegularizedPointSource q ε y (heatCoordinateShift 0 (-c) v) := by
      simpa only [sub_neg_eq_add, sub_add_cancel] using hv.spatial_shift (-c)
    simpa [heatCoordinateShift] using hconv hε hlt hv' (x + c)

end SBM
