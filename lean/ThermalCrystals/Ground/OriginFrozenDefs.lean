import ThermalCrystals.Ground.TheoremJTestedEquationStatements
import ThermalCrystals.Ground.TwoHolePotentialIncrement
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap PhysicalBoundary PhysicalSpectator Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S n
/-- The full receiver displacement contribution on the original unmasked column. -/
def frozenIncrement (g : GreenLocalRepresentative S E.cell.green)
    (X Y : Cell) (y : Phys) (ξ v : K) : ℂ :=
  (∫ p, (twoHoleOneTagIncrement M l hl g Y y p.2.2.2 : ℂ) * (conj (ξ p) * v p)
    ∂columnMeasure' S n) +
  (twoHoleSelectedPairIncrement g X Y 0 y : ℂ) * inner ℂ ξ v

end ThermalCrystals.Ground.GroundCell
