import ThermalCrystals.Ground.PhysicalSecondTagSignedSource
import ThermalCrystals.Ground.PhysicalSecondTagFirstFlux

/-! # The physical cutoff budget and both lower fluxes for one spectator gate -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity PhysicalBoundary GateKinetic
namespace GroundCell
section
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)
local notation "Ls" => Λ.supercell l hl
local instance sourceGateCarrierReal : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.complexToReal
local instance sourceGateColumnReal : InnerProductSpace ℝ (ColumnSpace' Ls n) := InnerProductSpace.complexToReal

end GroundCell
open GroundCell

end ThermalCrystals.Ground
