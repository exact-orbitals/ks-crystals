import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformLetterProduct
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstLowerCost
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerRetained
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection

/-! # Move the inner adjoint through each positive regular form derivative -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap GateKinetic LiftRegularity
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal normPhysicalGraph
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "H" => ColumnSpace' S n

open ContinuousLinearMap
open private receiverFormProjection from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Form
open private LiftRegularity.letter_projection_injective from
  ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection

set_option maxHeartbeats 400000 in
/-- The form action on the varying graph is fixed by its kinetic
readout. Every positive field derivative permits this transfer.
The zeroth field is already on the left of the signed equation. -/
theorem PhysicalSecondTagFields.m2_receiver_form
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative S E.cell.green}
    {c R : Phys} {δ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D) :
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let V := receiverFormProjection I T
    let K := (E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ
    let K₃ := K.compLpL 2 (volume : Measure Phys)
    ∀ (A : T.Carrier →L[ℝ] T.Carrier), J.comp A = K₃.comp J →
    ∃ L : Q.Carrier →L[ℝ] Q.Carrier, I.comp L = K.comp I ∧
      ∀ m r : ℕ, 0 < r → ∀ (dir : Fin r → Phys) (u : Column m (Column 3 Q.Carrier)),
        let Z := m1FormFlux V (F.lp r dir)
        A.adjoint.compLpL 2 volume (Z.compLpL 2 volume u) =
          Z.compLpL 2 volume ((L.compLpL 2 (volume : Measure Phys)).compLpL 2 volume u) := by
  intro I T J V K K₃ A gate
  let w := 8*δ/(l:ℝ)
  have g := m2_exists_smooth_flux_gate (Q := Q) w
  refine g.elim fun L act => ?_
  have action : I.comp L = K.comp I := act
  let L₃ := L.compLpL 2 (volume : Measure Phys)
  have compat (z : T.Carrier) : V (A z) = L₃ (V z) := by
    apply LiftRegularity.letter_projection_injective I (physicalEvaluation_injective Q)
    change J (A z) = I.compLpL 2 volume (L.compLpL 2 volume (V z))
    exact (DFunLike.congr_fun gate z).trans ((fiber_comp I K (V z)).trans
      ((congrArg (fun T => T.compLpL 2 volume (V z)) action).symm.trans (fiber_comp L I (V z)).symm))
  have mask (z : Q.Carrier) :
      Q.evaluation (L z) = twoHoleColumnMult S
        (twoHoleSmoothRep n (cellPoint S c) (cellPoint S R) w) (Q.evaluation z) :=
    (DFunLike.congr_fun act z).trans (twoHoleColumnMult_smoothRep S n _ _ w _).symm
  refine ⟨L,action,?_⟩
  intro m r hr dir u Z
  have eq : A.adjoint.comp Z = Z.comp L₃ := by
    apply ContinuousLinearMap.ext
    intro t
    apply ext_inner_right ℝ
    intro z
    change inner ℝ (A.adjoint (V.adjoint (secondTagFormAction (F.lp r dir) t))) z =
      inner ℝ (Z (L₃ t)) z
    exact (adjoint_inner_left A z _).trans ((adjoint_inner_left V (A z) _).trans
      ((congrArg (inner ℝ (secondTagFormAction (F.lp r dir) t)) (compat z)).trans
        (F.m1_form_move ha hD L mask hr dir t z)))
  exact (fiber_comp Z A.adjoint u).trans ((congrArg (fun T => T.compLpL 2 volume u) eq).trans
    (fiber_comp L₃ Z u).symm)

end ThermalCrystals.Ground.GroundCell
