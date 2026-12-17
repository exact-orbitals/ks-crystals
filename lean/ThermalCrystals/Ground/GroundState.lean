import ThermalCrystals.Ground.ColdDegreeCharts
import ThermalCrystals.Ground.ContactFromInputs
import ThermalCrystals.Ground.OneHoleInputs
import ThermalCrystals.Ground.GDSelectedRegularity
import ThermalCrystals.Ground.TwoHoleTailAssemblyFinal
import ThermalCrystals.Ground.TwoHoleContactInputs
import ThermalCrystals.Ground.ColdRowContactOnly

/-! # Ground contact from the conormal tail and both measured gains -/

set_option autoImplicit false
open MeasureTheory
namespace ThermalCrystals.Ground

/-- **Ground contact.** At every point of the cell, the ground-state densities of all large
supercells have a common positive lower bound. -/
theorem ground_contact {Λ : Lattice} (M : NeutralMotif Λ) : GroundContact M := by
  have first : twoHole_firstLiftLevel_statement :=
    @ColdGain.firstLiftFromTail twoHole_conormal_tail_2B_holds
  exact cold_contact_from_inputs cold_trace_jet cold_trace_residual
    (oneHoleNuclear_gd_regularity cold_trace_jet cold_trace_residual)
    (@twoHole_contact_inputs twoHole_conormal_tail_2B_holds first) first M

/-- **Representation in the ground state**: a convergent ground sequence and a periodic Green function with the
cold crystal boundary, for every neutral motif. -/
theorem ground_state_representation {Λ : Lattice} (M : NeutralMotif Λ) :
    (∃ ν : Measure Cell, IsFiniteMeasure ν ∧ ∃ G : GroundSequence M, G.Converges ν) ∧
    ∃ green : Cell → ℝ, IsPeriodicGreen Λ green ∧ ColdCrystalBoundary M green :=
  contactOnly_coldRow M (ground_contact M)

end ThermalCrystals.Ground
