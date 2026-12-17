import ThermalCrystals.Ground.PhysicalSecondTagGraphNorm

/-! # The ambient value on the physical second-tag domain -/

noncomputable section
set_option autoImplicit false

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

/-- Read the physical value through the graph equivalence of the chosen varying domain. -/
abbrev PhysicalSecondTagFields.varyingValue (F : PhysicalSecondTagFields Q a D K)
    (ha : 0 < a) (hD : 1 ≤ D) :
    (F.varyingDomain ha hD).Carrier →L[ℝ] Column 3 (ColumnSpace' (Λ.supercell l hl) n) :=
  (energyValue (n := 3) (Q.evaluation.restrictScalars ℝ)).comp
    (F.varyingDomain ha hD).toGraph.toContinuousLinearMap

end ThermalCrystals.Ground.GroundCell
