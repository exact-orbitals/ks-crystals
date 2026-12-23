module

public import ThermalCrystals.Ground.AngularSupportedColumn
public import ThermalCrystals.Ground.AngularColumn
public import ThermalCrystals.Ground.MultiplierGroundTagPoles

/-! # The ground column in the angular transverse Hilbert graph -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting ColumnRegularity TransverseDomain
namespace GroundCell
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure (Phys × Phys))

theorem ae_section_memLp {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [TopologicalSpace.SeparableSpace B] {u : Phys × Phys → B} (m : MemLp u 2 volP) :
    ∀ᵐ x ∂volY, MemLp (fun y => u (x,y)) 2 volY := by
  obtain ⟨p,hp⟩ := exists_curry_L2 m
  exact hp.mono fun x h => (Lp.memLp (p x)).ae_eq h

end GroundCell
end ThermalCrystals.Ground
