import ThermalCrystals.Ground.Contact
import ThermalCrystals.Ground.CFinalGDRetained
import ThermalCrystals.Ground.ShortLimit
import ThermalCrystals.Ground.SmearMoving
import ThermalCrystals.Ground.TwoHoleTailMomentBridge
import ThermalCrystals.Ground.TheoremJNormingLate
import ThermalCrystals.Ground.TheoremJTagMultiplierHolds
import ThermalCrystals.Ground.OneHoleHarmonicTrace
import ThermalCrystals.Ground.MaskedJetLocalKineticAndPair
import ThermalCrystals.Ground.GDGTInputs

/-! # Ground contact from the one-hole, nuclear, receiver and first-lift inputs

A bad density at any cell point gives a retained configuration, and the retained
configuration contradicts the receiver estimates and the first lift. -/

set_option autoImplicit false
open MeasureTheory
namespace ThermalCrystals.Ground
open PhysicalBoundary

/-- Ground contact for every neutral motif from the one-hole trace jet and residual, the
nuclear chart regularity, the two-hole receiver estimates and the first lift. -/
theorem cold_contact_from_inputs
    (jet : oneHole_trace_jet_statement) (res : oneHole_uniform_trace_residual_statement)
    (nuclear : oneHole_nuclear_chart_regularity_statement)
    (receiver : twoHole_receiver_statement) (first : twoHole_firstLiftLevel_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) : GroundContact M := by
  intro x
  rw [groundContactAt_iff]
  intro G hbad
  obtain ⟨c, rfl⟩ := greenProjection_surjective Λ x
  obtain ⟨T⟩ := cfinalGD_retained_of_bad_density
    (oneHole_harmonic_trace_asymptotics_of_slim_jet jet) nuclear
    FieldWeightedJets.masked_column_budgets_of_patch_inputs
    (cfinalGD_patchInputs_of_trace_data jet res) M c G hbad
  exact T.short_limit jet nuclear (@GroundCell.twoHole_base_mass_cap Λ)
    (GroundCell.smear_moving_mass Λ) (@exists_physical_normingTest_late Λ M)
    (@theoremJ_tagMultiplier_holds) receiver first

end ThermalCrystals.Ground
