import ThermalCrystals.Ground.MixedJetWord
import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.LiftVaryingCoulombFlux
import ThermalCrystals.Ground.PhysicalSecondTagSourceControls
import ThermalCrystals.Ground.GenericTwoTagExteriorMask

/-! # Theorem M: first differentiated receiver-pole fluxes at the top X-word

The `H_X^{d+3} H_y²(K)` first lift already pays the two terms with one
receiver derivative on the Coulomb drift. Their source rows are ambient
kinetic rows of y-order two. Take the localized X derivative of these
rows in the curried `L²_y` space and then use the physical Hardy test.
No transverse form column of y-order two is used in this estimate.
-/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace BoundedContinuousFunction ENNReal

namespace ThermalCrystals.Ground
open LiftRegularity

section Row

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end Row

section PhysicalFlux

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end PhysicalFlux

namespace GroundCell
open PhysicalBoundary GateKinetic
attribute [local instance 2200] IsScalarTower.left
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
  {hN : M.q * l ^ 3 = n + 2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
  {X Y : Cell} {δ C a D : ℝ} {B : ℕ → ℝ} {Q : E.NormingExteriorForm hN g X Y δ C}

local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S n
local notation "I" => Q.evaluation.restrictScalars ℝ

/-- The actual smooth gate on the frozen reference form. This transport uses
the existing differentiable symmetric spectator multiplier, not a graph premise. -/
theorem m2_exists_smooth_flux_gate (σ : ℝ) :
    ∃ A : Q.Carrier →L[ℝ] Q.Carrier,
      (I).comp A = ((twoHoleSmoothMask S n X Y σ).restrictScalars ℝ).comp I := by
  have hb (q : SectorConfig n) : |twoHoleSmoothRep n X Y σ q| ≤ 1 :=
    (abs_of_nonneg (twoHoleSmooth_nonneg X Y σ n (0, 0, 0, q))).symm ▸
      twoHoleSmooth_le_one X Y σ n (0, 0, 0, q)
  have adm := exists_physical_secondTagMask Q (twoHoleSmoothFirstDerivatives S n X Y σ)
    hb (twoHoleSmoothRep_perm n X Y σ)
  have eq : twoHoleColumnMult S (twoHoleSmoothRep n X Y σ) = twoHoleSmoothMask S n X Y σ :=
    ContinuousLinearMap.ext (twoHoleColumnMult_smoothRep S n X Y σ)
  rwa [eq] at adm


end GroundCell

end ThermalCrystals.Ground
