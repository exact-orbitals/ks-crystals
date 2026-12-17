import ThermalCrystals.Ground.PhysicalGroundPrimaryDilation
import ThermalCrystals.Ground.PhysicalSquaredProbeForce
import ThermalCrystals.Ground.PhysicalVaryingDilationProbe

/-! # The observed ground-state force on every squared-gate test -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary ColumnEngine TransverseDomain LiftRegularity GateKinetic
local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2:ℝ≥0∞)≠⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "H" => Lp K 2 μ

end ThermalCrystals.Ground.GroundCell
