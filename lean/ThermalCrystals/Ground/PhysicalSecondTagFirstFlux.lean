import ThermalCrystals.Ground.PhysicalSecondTagFlux

/-! # The first physical form-derivative flux for a neutral motif -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic LiftRegularity
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)
local notation "S" => Λ.supercell l hl
local instance physicalFirstFluxCarrierReal : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.complexToReal
local instance physicalFirstFluxColumnReal : InnerProductSpace ℝ (ColumnSpace' S n) := InnerProductSpace.complexToReal

end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground
open PhysicalBoundary GroundCell

end ThermalCrystals.Ground
