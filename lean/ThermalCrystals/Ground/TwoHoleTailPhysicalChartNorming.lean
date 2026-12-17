import ThermalCrystals.Ground.GenericAngularTransverseMask

/-!
# The graph norm of the transverse chart

`chart_norming`, kept apart from `TwoHoleTailPhysicalMaskFactor` so that the plain
quotient bound can use the norm splitting without importing the mask factorization.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

namespace TransverseDomain

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "volY" => (volume : Measure Phys)

/-- The graph norm of the transverse chart splits into the spectator norm and the three
transverse derivative norms. -/
theorem chart_norming (E : Q →L[ℂ] Lp K 2 volY) (inj : Function.Injective E) (w : graph E) :
    ‖w‖ ^ 2 = ‖(chart E inj).spectator w‖ ^ 2 + ∑ i, ‖(chart E inj).dy i w‖ ^ 2 := by
  change ‖w.val‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

end TransverseDomain

end ThermalCrystals.Ground.ColumnEngine
