module

public import ThermalCrystals.Ground.ConormalWindowChart
public import ThermalCrystals.Ground.LiftColumnCut
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import ThermalCrystals.Ground.ConormalNestedPlateau
public import ThermalCrystals.Ground.AngularGroundGraphTest
public import ThermalCrystals.Ground.MultiplierPeriodicSymbol
public import ThermalCrystals.Ground.ConormalScalarEquation
public import ThermalCrystals.Ground.HeldFormToMode
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import ThermalCrystals.Ground.LiftedCuspSourceTest
public import ThermalCrystals.Ground.ConormalFlexibleCutoff
public import ThermalCrystals.Ground.ConormalGraphFamily

/-! # The primary Coulomb source of the original localized row -/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity ColumnRegularity
attribute [local instance] InnerProductSpace.complexToReal
local notation "μ" => (volume : Measure Phys)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- The positive primary Coulomb term appearing on the right of the parent kinetic equation. -/
def parentPrimaryPole (Z : ℝ) (u : Column 3 H) : Column 3 H := jetColumn (fun x : Phys => Z • (‖x‖⁻¹ • u x))

theorem parentPrimaryPole_ae (Z : ℝ) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) :
    ⇑(parentPrimaryPole Z u)=ᵐ[μ] fun x : Phys => Z • (‖x‖⁻¹ • u x) :=
  jetColumn_ae ((column_div_radius_memLp (Lp.memLp u) (fun j => Lp.memLp (g j))
    (hasHilbertWeakGradientN_three_iff.mp weak)).const_smul Z)

end ThermalCrystals.Ground
