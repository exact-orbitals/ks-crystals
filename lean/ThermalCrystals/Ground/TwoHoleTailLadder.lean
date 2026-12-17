import ThermalCrystals.Ground.TwoHoleTailBaseMass

/-!
# The stage ladder: signs of the energy parts

`xEnergy_nonneg`, `invEnergy_nonneg`: the `x`-energy and the inverse-radius energy of an
`AngularEnergySection` are nonnegative.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

namespace ColumnEngine

namespace AngularEnergySection
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ} {A : AngularEnergyFibre H Q ny} {k : ℕ} {a δ : ℝ}

theorem xEnergy_nonneg (D : AngularEnergySection A k a δ) : 0 ≤ D.xEnergy :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem invEnergy_nonneg (D : AngularEnergySection A k a δ) : 0 ≤ D.invEnergy :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

variable [TopologicalSpace.SeparableSpace H] {ε : ℝ}

end AngularEnergySection

end ColumnEngine


namespace GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b r D : ℝ}
local notation "L" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)


end GroundCell

end ThermalCrystals.Ground
