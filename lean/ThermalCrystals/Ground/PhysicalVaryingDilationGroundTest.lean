import Mathlib.MeasureTheory.Measure.SeparableMeasure
import ThermalCrystals.Ground.PhysicalConormalFixedTower

/-! # A physical varying gate whose squared tests are admissible on the Euler row -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain LiftRegularity GroundCell PhysicalBoundary GateKinetic
attribute [local instance] InnerProductSpace.complexToReal
local notation "μ" => (volume : Measure Phys)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "S" => Λ.supercell l hl
local notation "H₀" => ColumnSpace' S n
local notation "B₀" => ball (0:Phys) b
private abbrev gateGraphSpace {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (E : U →L[ℝ] V) :
    NormedSpace ℝ (energyGraph 3 E) := inferInstance
local instance gatePhysicalGraph : NormedSpace ℝ (energyGraph 3 (Q.evaluation.restrictScalars ℝ)) :=
  gateGraphSpace (Q.evaluation.restrictScalars ℝ)

end GroundCell
end ThermalCrystals.Ground
