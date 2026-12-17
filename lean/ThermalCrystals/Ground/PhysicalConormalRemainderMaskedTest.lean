import ThermalCrystals.Ground.PhysicalConormalSpectatorMask
import ThermalCrystals.Ground.PhysicalConormalSupportedAction
import ThermalCrystals.Ground.PhysicalFrozenSource

/-! # The original frozen remainder tested by one narrower exterior spectator cutoff -/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C} {K : ℕ → ℝ}
local notation "S" => Λ.supercell l hl
local notation "P" => Phys × Phys

/-- A kinetic test with one narrower exterior and one scalar y cutoff is
fixed by the outer exterior multiplier on the conormal ground column. -/
theorem twoHoleColumnMult_fixed_test {outer inner : Rep n}
    (plateau : ∀ q, outer q*inner q=inner q)
    (s : ℝ) (v : ColumnSpace' S n) :
    twoHoleColumnMult S outer (s • twoHoleColumnMult S inner v)=s • twoHoleColumnMult S inner v := by
  rw [ContinuousLinearMap.map_smul_of_tower]
  apply congrArg (s • ·)
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae outer (twoHoleColumnMult S inner v),twoHoleColumnMult_ae inner v] with q oq iq
  rw [oq,iq,←mul_assoc,←Complex.ofReal_mul,plateau]

end ThermalCrystals.Ground.GroundCell
