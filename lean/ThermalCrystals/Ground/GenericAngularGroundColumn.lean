import ThermalCrystals.Ground.GenericAngularSupportedColumn
import ThermalCrystals.Ground.GenericAngularTransverseTests
import ThermalCrystals.Ground.GenericAngularPhysicalColumn
import ThermalCrystals.Ground.GenericMultiplierGroundTagPoles

/-! # The actual ground column in the angular transverse Hilbert graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine TransverseDomain
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "n" => M.q*l^3-2
local notation "K" => ColumnSpace' S n
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure (Phys × Phys))

private theorem tagCoords_symm_preserving : MeasurePreserving (⇑jointTagCoords.symm) volume volume :=
  MeasurePreserving.symm jointTagCoords.toHomeomorph.toMeasurableEquiv jointTagCoords_preserving

private theorem ae_section_memLp {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [TopologicalSpace.SeparableSpace B] {u : Phys × Phys → B} (m : MemLp u 2 volP) :
    ∀ᵐ x ∂volY, MemLp (fun y => u (x,y)) 2 volY := by
  obtain ⟨p,hp⟩ := exists_curry_physical_L2 m
  exact hp.mono fun x h => (Lp.memLp (p x)).ae_eq h

end GroundCell
end ThermalCrystals.Ground
