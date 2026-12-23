module

public import ThermalCrystals.Ground.LiftInteriorEquation
public import ThermalCrystals.Ground.LiftModeEnergyEquation

/-! # Local differentiation on the range of the squared mask -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
variable {n : ℕ} {F H V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace F] in
/-- Transverse multiplication commutes with the lifted tag cutoff. -/
theorem transverseMask_cutEnergy (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A=K.comp I) (χ : Cutoff n) (θ : energyGraph n I) :
    transverseMask I A K compat (cutEnergy I χ θ)=cutEnergy I χ (transverseMask I A K compat θ) := by
  apply ext_inner_left ℝ
  intro z
  simp only [energy_inner,transverseMask_transverse,cutEnergy_transverse,cutEnergy_gradient,
    transverseMask_value,transverseMask_gradient,cutColumn_compLp,map_add]

end ThermalCrystals.Ground.LiftRegularity
