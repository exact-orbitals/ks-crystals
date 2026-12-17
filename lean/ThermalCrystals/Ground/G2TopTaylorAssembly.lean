import ThermalCrystals.Ground.G2TopTaylorRows
import ThermalCrystals.Ground.G2TopReceiverAssembly
import ThermalCrystals.Ground.G1RetainedTail

/-! # The two source levels with the separately supplied first lift -/

namespace ThermalCrystals.Ground

/-- Use the first lift only at the padded field rows requested by the
lower slots. The conormal input supplies G1 and the T2 shell rows. -/
theorem twoHole_lifted_sources_2G_of_2B_and_firstLift
    (h2B : twoHole_conormal_tail_2B_statement)
    (hFirst : twoHole_firstLiftLevel_statement) :
    twoHole_lifted_sources_2G_statement :=
  twoHole_lifted_sources_2G_of_lower_rows h2B (twoHole_lifted_sources_G1_of_2B h2B)
    hFirst @g2_top_taylor_rows

end ThermalCrystals.Ground
