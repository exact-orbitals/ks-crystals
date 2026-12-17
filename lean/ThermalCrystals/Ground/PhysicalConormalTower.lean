import ThermalCrystals.Ground.PhysicalConormalNested
import ThermalCrystals.Ground.PhysicalConormalGroundEquation
import ThermalCrystals.Ground.PhysicalConormalNorming
import ThermalCrystals.Ground.PhysicalConormalGroundSupport
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import ThermalCrystals.Ground.PhysicalConormalDepthScales
import ThermalCrystals.Ground.PhysicalConormalInteriorStep
import ThermalCrystals.Ground.PhysicalConormalRestrict

/-! # Native conormal interior steps at every finite depth -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep
open TransverseDomain
variable {F Q K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 (volume : Measure Phys)

/-- All the physical data of a conormal step that the original equation or a
narrower test can see. -/
structure PhysicalReadout {G : AngularChartDomain F Q H 3} (s : ConormalInteriorStep G)
    (J : G.Mask) (U : Set Phys) (χ : ℝ → ℝ) (Z ζ C : ℝ) (A : Phys → Q → Q → ℂ) : Prop where
  mask : s.J=J
  region : s.U=U
  cutoff : s.χ=χ
  velocity : s.vel.row=radialVelocity 0
  primary : s.Z=Z
  secondary : s.ζ=ζ
  shift : s.κ=C+ζ^2/2
  action : ∀ x∈s.U, ∀ f h, s.F₀.val x f h=A x (G.spectator f) (G.spectator h)

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C α D r b : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "S" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)

end ThermalCrystals.Ground.GroundCell
