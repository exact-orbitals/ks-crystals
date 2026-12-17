import ThermalCrystals.Ground.PhysicalGaugedJoint
import ThermalCrystals.Ground.GenericAngularGroundTensorEquation
import ThermalCrystals.Ground.PhysicalFrozenSource

/-! # Frozen form and multiplication source on the actual squared spectator test -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ComplexConjugate ContDiff ENNReal
namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity ColumnEngine PhysicalBoundary GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "Ls" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)
local notation "ν" => (volume : Measure Phys)
attribute [local instance] InnerProductSpace.complexToReal

private theorem scalar_regular (Γ : GroundCell M l hl) {n : ℕ} (hN : N=n+2) (gr : GreenLocalRepresentative Ls Γ.cell.green)
    (X Y : Cell) (z : P) (u v : ColumnSpace' Ls n) (r : ℝ) :
    (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) z.1 z.2 (r • u) v).re =
    (r • conj (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) z.1 z.2 u v)).re := by
  have eqn := congrArg Complex.re (Γ.twoHoleShiftedFormPair_smul hN gr X Y 0 z.1 z.2 u v (r:ℂ) 1)
  have same : (r : ℂ) • u = r • u := Complex.coe_smul r u
  rw [same] at eqn
  simpa [twoHoleShiftedFormPair,Complex.real_smul] using eqn

end ThermalCrystals.Ground.GroundCell
