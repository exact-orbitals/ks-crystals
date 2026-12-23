module

public import ThermalCrystals.Ground.MixedSobolevIterated
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.EvaluationHolder
public import ThermalCrystals.Ground.LeadingTraceDipole

/-!
# Reflections and linear maps of functions with mixed Sobolev derivatives

If the continuous representative is even in `X`, then so is the trace at `X` with values in `L²`
of the second variable. Point values commute with continuous linear maps.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground

namespace MixedSobolev

/-- If the continuous representative is even in `X`, then the trace at `X` is an even function of
`X`. -/
theorem tagProfile_even {d : ℕ} (g : WeightedFourier d)
    (h : ∀ (X : PartialWaveSpace d) (y : Phys), representative g (-X, y) = representative g (X, y)) :
    Function.Even (tagProfile g) := by
  intro X
  apply besselValue_injective
  funext y
  rw [← representative_eq_besselValue, ← representative_eq_besselValue]
  exact h X y

/-- The continuous function given by a weighted Fourier transform is linear in the transform. -/
theorem besselValue_sub (u v : SecondVariableL2) (y : Phys) :
    besselValue (u - v) y = besselValue u y - besselValue v y := by
  simp only [besselValue, inner_sub_right]

end MixedSobolev

/-- Point values commute with continuous linear maps. -/
theorem mixedPointValue_clm {n m a b : ℕ} (hna : n < 2 * a) (hmb : m < 2 * b)
    {K K' : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [InnerProductSpace ℝ K']
    [IsScalarTower ℝ ℂ K'] [CompleteSpace K']
    {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K}
    (hJ : IsMixedSobolevJet a b J) (T : K →L[ℝ] K') (X : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    mixedPointValue (fun w v z => T (J w v z)) X y = T (mixedPointValue J X y) := by
  obtain ⟨_, _, hD⟩ := mixed_pointValue.{0} n m a b hna hmb
  have h1 := hD K J hJ
  have h2 := hD K' _ (hJ.map_clm T)
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      T (mixedPointValue J z.1 z.2) := T.continuous.comp h1.1
  have hae : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      mixedPointValue (fun w v z => T (J w v z)) z.1 z.2) =ᵐ[volume]
      fun z => T (mixedPointValue J z.1 z.2) := by
    filter_upwards [h1.2.1, h2.2.1] with z hz1 hz2
    rw [hz2, hz1]
  have := (Continuous.ae_eq_iff_eq volume h2.1 hc).1 hae
  exact congrFun this (X, y)

end ThermalCrystals.Ground
