import ThermalCrystals.Ground.TheoremJTagMultiplier
import ThermalCrystals.Ground.TheoremJPairDerivBridge

/-!
# (C6-mult) outright

`theoremJ_tagMultiplier_holds` composes the conditional (C6-mult) theorem
`theoremJ_tagMultiplier_of_pairDeriv` with the (C6-pair) bridge `theoremJ_pairDeriv_bounded_of_m6`.
-/

namespace ThermalCrystals.Ground

/-- **(C6-mult) outright.** -/
theorem theoremJ_tagMultiplier_holds : theoremJ_tagMultiplier_statement :=
  theoremJ_tagMultiplier_of_pairDeriv theoremJ_pairDeriv_bounded_of_m6

end ThermalCrystals.Ground
