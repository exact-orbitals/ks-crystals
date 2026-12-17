import ThermalCrystals.Ground.PhysicalSecondTagMask
import ThermalCrystals.Ground.LiftSecondTagFormFlux

/-! # Spectator form flux on the physical second-tag graph -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic LiftRegularity
attribute [local instance 2200] IsScalarTower.left
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)
local notation "S" => Λ.supercell l hl
local instance physicalFluxCarrierReal : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.complexToReal
local instance physicalFluxColumnReal : InnerProductSpace ℝ (ColumnSpace' S n) := InnerProductSpace.complexToReal

/-- The graph instances are inferred on the abstract Hilbert spaces before
specializing to the two nested physical column spaces. -/
abbrev SecondTagDomainAt {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (I : E →L[ℝ] H)
    (B : Lp (E →L[ℝ] E) ∞ (volume : Measure Phys)) :=
  SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B)

/-- The full physical mixed form at (0,y), with the y-gradient coefficient 1/2. -/
def PhysicalSecondTagFields.varyingDomain (ha : 0<a) (hD : 1≤D) :
    SecondTagDomainAt (Q.evaluation.restrictScalars ℝ) (F.lp 0 Fin.elim0) :=
  Nonempty.some (secondTagVaryingDomain (Q.evaluation.restrictScalars ℝ) (F.lp 0 Fin.elim0)
    (one_div_pos.mpr (zero_lt_one.trans_le hD)) (div_le_one (zero_lt_one.trans_le hD) |>.mpr hD) hD
    (F.lp_symmetric ha 0 Fin.elim0) (F.lp_comparison ha))

section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end

end ThermalCrystals.Ground.GroundCell
