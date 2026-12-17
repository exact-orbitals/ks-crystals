import ThermalCrystals.Ground.TwoHoleTailDomination
import ThermalCrystals.Ground.TwoHoleTailStepCosts
import ThermalCrystals.Ground.PhysicalConormalInteriorStep

/-!
# The physical conormal chart: notation

* `AngularChartDomain.Column`: the `L²` columns of a chart's energy fibre, with the fibre's own
  normed structure.
* `mYb b`: the transverse support set of the root chart is measurable.

Lean notes: the column is typed as `G.Column` (the fibre's own normed structure), the graph's
inner product instance is passed explicitly, and the existential is opened with `choose`;
instance search and `obtain` on these graph types do not finish in reasonable time.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

namespace ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- The L² columns of a chart's energy fibre, with the fibre's own normed structure. -/
abbrev AngularChartDomain.Column {F Q H : Type*} {_ : NormedAddCommGroup F} {_ : NormedSpace ℂ F}
    {_ : NormedAddCommGroup Q} {_ : NormedSpace ℂ Q} {_ : NormedAddCommGroup H} {_ : InnerProductSpace ℂ H}
    {n : ℕ} (_G : AngularChartDomain F Q H n) : Type _ :=
  Lp F 2 μ

end ColumnEngine

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b r D : ℝ}
local notation "L" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)

set_option linter.style.haveILetI false

/-- The transverse support set of the root chart. -/
abbrev mYb (b : ℝ) : MeasurableSet (ball (0:Phys) b) := measurableSet_ball


end GroundCell

end ThermalCrystals.Ground
