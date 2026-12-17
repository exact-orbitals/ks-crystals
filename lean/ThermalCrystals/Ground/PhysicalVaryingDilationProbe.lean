import ThermalCrystals.Ground.PhysicalVaryingDilationGroundTest

/-! # Supported varying tests using the actual original-Hessian observation -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain LiftRegularity GroundCell PhysicalBoundary GateKinetic
attribute [local instance] InnerProductSpace.complexToReal
local notation "μ" => (volume : Measure Phys)
namespace GroundCell
open private column_mult_plateau from ThermalCrystals.Ground.PhysicalConormalSpectatorMask
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "S" => Λ.supercell l hl
local notation "H₀" => ColumnSpace' S n
local notation "B₀" => ball (0:Phys) b
private abbrev probeGraphSpace {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (E : U →L[ℝ] V) :
    NormedSpace ℝ (energyGraph 3 E) := inferInstance
local instance probePhysicalGraph : NormedSpace ℝ (energyGraph 3 (Q.evaluation.restrictScalars ℝ)) :=
  probeGraphSpace (Q.evaluation.restrictScalars ℝ)

end GroundCell
end ThermalCrystals.Ground
