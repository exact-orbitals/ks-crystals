import ThermalCrystals.Ground.LiftJointColumns
import ThermalCrystals.Ground.LiftSliceTransport

/-! # Read a Y-outer L² column in X order

Use a joint representative only to define the change of order.
Any other representative gives the very same X column.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.LiftRegularity.SliceTransport

variable {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Change the outer variable from Y to X. -/
def inXOrder (y : Column m (Column n H)) : Column n (Column m H) :=
  topZeroSlices (fun z : Space n × Space m => (SliceRecovery.realizeWithNorm y).choose z.swap)

/-- Both columns come from one square-integrable function of (X,Y). -/
theorem inXOrder_spec (y : Column m (Column n H)) :
    ∃ f : Space n × Space m → H, MemLp f 2 volume ∧
      y = topZeroOuter f ∧ inXOrder y = topZeroSlices f := by
  let g := (SliceRecovery.realizeWithNorm y).choose
  have mg : MemLp g 2 volume := (SliceRecovery.realizeWithNorm y).choose_spec.1
  have rep : topZeroSlices g = y := (SliceRecovery.realizeWithNorm y).choose_spec.2.1
  refine ⟨fun z => g z.swap, memLp_swap mg, ?_, rfl⟩
  simpa only [topZeroOuter, Prod.swap_swap] using rep.symm

/-- A later physical construction may use its own representative. -/
theorem inXOrder_eq {y : Column m (Column n H)} {f : Space n × Space m → H}
    (mf : MemLp f 2 volume) (eq : y = topZeroOuter f) :
    inXOrder y = topZeroSlices f := by
  obtain ⟨g, mg, outer, inner⟩ := inXOrder_spec y
  exact inner.trans (eq_of_outer_eq mg mf (outer.symm.trans eq))

end ThermalCrystals.Ground.LiftRegularity.SliceTransport
