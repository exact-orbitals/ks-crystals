import ThermalCrystals.Ground.PhysicalConormalReferenceHessian

/-! # The original observed ground column supplies the primary Euler force -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine TransverseDomain
local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2:ℝ≥0∞)≠⊤) := ⟨ENNReal.ofNat_ne_top⟩

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "H" => Lp K 2 μ

end GroundCell
end ThermalCrystals.Ground
