import ThermalCrystals.Ground.G2TopTaylorAssembly
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Lifts
import ThermalCrystals.Ground.TwoHoleTheoremMFinalAssembly

/-! # Two-hole estimates for ground contact

The source estimate precedes the receiver estimate. Both use the same
tail and first lift. A proof of the first lift must be independent of
the receiver.
-/

set_option autoImplicit false
namespace ThermalCrystals.Ground

/-- The conormal tail and first mixed lift give the receiver estimates. The source
estimate is an intermediate step. -/
theorem twoHole_contact_inputs (tail : twoHole_conormal_tail_2B_statement)
    (first : twoHole_firstLiftLevel_statement) : twoHole_receiver_statement := by
  have sources : twoHole_lifted_sources_2G_statement :=
    @twoHole_lifted_sources_2G_of_2B_and_firstLift tail first
  exact @twoHole_receiver_of_receiver_top_lifts tail sources first
    (@twoHoleTheoremM_receiver_top_lifts_of_2B_2G_first tail sources first)

end ThermalCrystals.Ground
