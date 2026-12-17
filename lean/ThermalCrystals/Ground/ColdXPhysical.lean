import ThermalCrystals.Ground.ColdPhysicalMask
import ThermalCrystals.Ground.ColdXTranspose
import ThermalCrystals.Ground.TheoremJTestedEqPlateau

/-! # Locality of the physical form in the X transfer

The mask on the left acts on the form domain. Only the ambient value
of the right argument is required to lie on its plateau.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity PhysicalBoundary GateKinetic GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn g X Y σ C}
local notation "S" => Λ.supercell l hl

/-- Use the physical mask radius δ for the form action and the plateau test.
The exterior radius σ of the reference form is already in cell coordinates. -/
theorem physicalMaskLocal (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a)
    (δ : ℝ) (A : Q.Carrier →L[ℝ] Q.Carrier) :
    let r := maskCellRadius l δ
    let I := Q.evaluation.restrictScalars ℝ
    let J := (twoHoleSmoothMask S n X Y r).restrictScalars ℝ
    I.comp A = J.comp I → MaskLocal I J A (F.lp 0 Fin.elim0) := by
  intro r I J cmp
  have dom (u : Q.Carrier) : TwoHoleFormDomain X Y σ (Q.evaluation u) :=
    (Q.mem_domain_iff _).mpr ⟨u, rfl⟩
  have act (u : Q.Carrier) : Q.evaluation (A u) = twoHoleSmoothMask S n X Y r (Q.evaluation u) :=
    DFunLike.congr_fun cmp u
  have sym := cellMask_complex_symmetric S n X Y r
  filter_upwards [F.lp_ae 0 Fin.elim0] with y e
  intro u z fixed
  change twoHoleSmoothMask S n X Y r (Q.evaluation z) = Q.evaluation z at fixed
  have flip (b : Q.Carrier) : inner ℝ (F.op 0 Fin.elim0 y b) z =
      inner ℝ (F.op 0 Fin.elim0 y z) b :=
    (F.symmetric ha 0 Fin.elim0 y b z).trans (real_inner_comm _ _)
  have mass : inner ℂ (Q.evaluation z) (twoHoleSmoothMask S n X Y r (Q.evaluation u)) =
      inner ℂ (Q.evaluation z) (Q.evaluation u) :=
    (sym (Q.evaluation z) (Q.evaluation u)).symm.trans
      (congrArg (fun h => inner ℂ h (Q.evaluation u)) fixed)
  rw [e, flip (A u), flip u, F.clip_pair, F.clip_pair]
  simp only [secondTagMatrixJet, iteratedFDeriv_zero_apply, referenceChartPair,
    twoHoleShiftedFormPair, act, mass,
    E.twoHoleRegularFormPair_smoothMask_of_fixed hn g X Y
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) 0 (chartClip a y)
      (dom z).memH1 fixed (dom u).memH1]

end ThermalCrystals.Ground.ColdGain
