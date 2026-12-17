import ThermalCrystals.Ground.PhysicalConormalWindowChart
import ThermalCrystals.Ground.GenericAngularTagPlateau
import ThermalCrystals.Ground.PhysicalConormalFirstEnergy
import ThermalCrystals.Ground.GenericMultiplierTagLadder
import ThermalCrystals.Ground.GenericAngularGaugedFirstNorm
import ThermalCrystals.Ground.GenericAngularTransverseTests

/-! # A common primary H² representative in the transverse L² space -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine TransverseDomain
open private primary_H2 primary_family_weak sectorX from ThermalCrystals.Ground.GenericAngularPrimaryKinetic
open private cd cd_smooth from ThermalCrystals.Ground.GenericAngularGroundGaugeSlice
open private add_centres_preserving from ThermalCrystals.Ground.GenericAngularGaugedProduct
open private gauge_joint_mem from ThermalCrystals.Ground.GenericAngularGaugedFibre
open private twoTagChartLift_memLp twoTag_cutoff_gradient from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private constant_jet from ThermalCrystals.Ground.GenericAngularTagPlateau
local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys×Phys))

/-- The primary value, all three first and all nine mixed derivatives in one
transverse Hilbert norm. Both derivative relations are distributional. -/
structure PrimaryReference (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  val : Lp H 2 μ
  first : Fin 3 → Lp H 2 μ
  second : Fin 3 → Fin 3 → Lp H 2 μ
  weak : HasHilbertWeakGradient val (fun i => first i)
  weakFirst : ∀ i, HasHilbertWeakGradient (first i) (fun e => second i e)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "Fam" => ℕ → SpaceSpinL2 S N

end GroundCell
end ThermalCrystals.Ground
