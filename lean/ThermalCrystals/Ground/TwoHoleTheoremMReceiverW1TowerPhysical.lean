import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Actions
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Form
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Chart
import ThermalCrystals.Ground.TwoHoleTheoremMTopCoulombFlux

/-! # The field clause of the first frozen Theorem M rectangle -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic AxisBootstrap LiftRegularity M1Tight
open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)
local notation "H" => ColumnSpace' S n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1150000 in
/-- The half-scale field equation uses D and its nested source uses D₃.
They are the same wide observation. Lift K twice to change the test
to the sharp field gate. No division by a smooth cutoff is required. -/
theorem m1_tower_root_gates (E : GroundCell M l hl)
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative S E.cell.green}
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ C : ℝ} (hδ : 0 < δ)
    (Q : E.NormingExteriorForm hn green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C) :
    let I := Q.evaluation.restrictScalars ℝ
    let K := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
    let W := ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ o .field)).restrictScalars ℝ
    let D := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o 1 0 (δ/2) 2)).restrictScalars ℝ
    let D₃ := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o 1 0 δ 3)).restrictScalars ℝ
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o 1 0 δ 2)).restrictScalars ℝ
    D = W ∧ D₃ = W ∧ (∀ x : H, P x = K (W x)) ∧
      (∀ x : H, W (W ((K.comp K) x)) = P (P x)) ∧
      ∃ A : Q.Carrier →L[ℝ] Q.Carrier, I.comp A = (K.comp K).comp I := by
  intro I K W D D₃ P
  have e := E.twoHoleDepthMask_comp_weight μ hμ c R Z ζ o 1 0 (δ/2) 2
  have f := E.twoHoleDepthMask_comp_weight μ hμ c R Z ζ o 1 0 δ 3
  rw [twoHoleDepthSmoothMask,show 8*(δ/2)/(2:ℝ)^2 = δ by ring] at e
  rw [twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^3 = δ by ring] at f
  have left : ∀ x : H, P x = K (W x) := (E.m1_gate_actions μ hμ c R Z ζ o hδ .field).1
  have right (x : H) : W (K x) = P x := by
    have sharp := (mode_gate E μ hμ c R Z ζ o hδ .field).2
    change E.twoHolePhysicalSmoothMask c R δ (E.twoHoleWeightW1Mul μ c R Z ζ o .field
      (E.twoHolePhysicalSmoothMask c R (2*δ) x)) = P x
    rw [E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ o (2*δ) .field,
      E.twoHolePhysicalSmoothMask_comp_of_two_le' c R hδ le_rfl]
    exact (sharp x).symm
  refine ⟨?_,?_,left,?_,?_⟩
  · unfold D
    rw [← e]
    <;> rfl
  · unfold D₃
    rw [← f]
    <;> rfl
  · intro x
    have inner : W (K (K x)) = K (P x) :=
      (right (K x)).trans ((left (K x)).trans (congrArg K (right x)))
    exact (congrArg W inner).trans (right (P x))
  · obtain ⟨A,hA⟩ := m2_exists_smooth_flux_gate (Q := Q) (2*δ/(l:ℝ))
    have act (x : Q.Carrier) : I (A x) = K (I x) := DFunLike.congr_fun hA x
    exact ⟨A.comp A,ContinuousLinearMap.ext fun x => (act (A x)).trans (congrArg K (act x))⟩

end ThermalCrystals.Ground.GroundCell
