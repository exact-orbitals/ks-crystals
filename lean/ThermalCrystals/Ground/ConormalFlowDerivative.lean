module

public import ThermalCrystals.Ground.ConormalDilationFlow
public import ThermalCrystals.Ground.ConormalRotationFlow
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Distributional limits for every physical conormal flow -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity.ConormalGenerator

/-- Point flow for one letter of a conormal word. -/
def flow : ConormalGenerator → ℝ → Phys → Phys
  | .dilation, t, x => Real.exp t • x
  | .rotation j, t, x => rotationFlow j t x

@[simp] theorem flow_zero (V : ConormalGenerator) (x : Phys) : V.flow 0 x = x := by
  cases V <;> simp [flow]

/-- For a weak H¹ column, the slope of every transported test is the
test paired against the new conormal gradient. This recovers the distributional
candidate directly from the preceding derivative. -/
theorem tendsto_test_difference {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : ConormalGenerator) {u : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 (volume : Measure Phys)) (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys))
    (hw : HasHilbertWeakGradient u g) (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => t⁻¹ • ((∫ x : Phys, φ x • u (V.flow t x)) - ∫ x : Phys, φ x • u x))
      (𝓝[≠] 0) (𝓝 (∫ x : Phys, φ x • V.ofGradient g x)) := by
  have hd : HasDerivAt (fun t : ℝ => ∫ x : Phys, φ x • u (V.flow t x))
      (-∫ x : Phys, (V.testDerivative φ x+V.div*φ x) • u x) 0 := by
    cases V with
    | dilation => simpa only [flow,div_dilation] using dilation_weak_deriv_transport hu φ hφ hc
    | rotation j => simpa only [flow,div_rotation,zero_mul,add_zero] using rotation_weak_deriv_transport hu j φ hφ hc
  have h := V.weakDerivative_ofGradient univ hu hg hw φ hφ hc (subset_univ _)
  rw [h,neg_neg] at hd
  simpa only [zero_add,flow_zero] using hd.tendsto_slope_zero

end ThermalCrystals.Ground.ColumnRegularity.ConormalGenerator
