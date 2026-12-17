import ThermalCrystals.Ground.PhysicalGroundSquaredDilationForce

/-! # The ungated primary force in the scalar tensor equation -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open GroundCell LiftRegularity ColumnEngine TransverseDomain PhysicalBoundary
local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2:ℝ≥0∞)≠⊤) := ⟨ENNReal.ofNat_ne_top⟩

section Generic
attribute [local instance] InnerProductSpace.complexToReal

end Generic

namespace GroundCell
variable {Λ : Lattice} {mot : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell mot l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => mot.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "H" => Lp K 2 μ

end GroundCell
end ThermalCrystals.Ground
