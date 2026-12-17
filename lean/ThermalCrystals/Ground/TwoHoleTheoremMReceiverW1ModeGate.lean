import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Actions
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Chart

/-! # The δ seed and the actual 2δ field and G1 observations -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap GateKinetic
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S (M.q*l^3-2)

/-- Exact absorption in the order used on the physical seed. -/
private theorem mode_gate (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : TwoHoleWeightW1) :
    let P := twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o t.exponents.1 t.exponents.2 δ 2)
    let J := E.twoHolePhysicalSmoothMask c R δ
    let B := E.twoHolePhysicalSmoothMask c R (2*δ)
    let W := E.twoHoleWeightW1Mul μ c R Z ζ o t
    (∀ x : K, P (J x) = P x) ∧ (∀ x : K, P x = B (W x)) := by
  intro P J B W
  have eq : P = B.comp W := by
    have a := E.twoHoleDepthMask_comp_weight μ hμ c R Z ζ o t.exponents.1 t.exponents.2 δ 2
    rw [twoHoleDepthSmoothMask, show 8*δ/(2:ℝ)^2 = 2*δ by ring] at a
    exact a.symm
  rw [eq]
  refine ⟨?_,fun _ => rfl⟩
  intro x
  change B (E.twoHoleWeightW1Mul μ c R Z ζ o t (E.twoHolePhysicalSmoothMask c R δ x)) =
    B (E.twoHoleWeightW1Mul μ c R Z ζ o t x)
  rw [E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ o δ t]
  exact E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl _

set_option maxHeartbeats 1150000 in
/-- Take the two outputs from one G1 call, at one degree, g and δ.
The source keeps its δ/2 sharp cutoff even at rung three. This
identifies all the ordered y tests and X words needed by the caller. -/
theorem m1_mode_g1_words (hN : 2 ≤ M.q*l^3) (g : GreenLocalRepresentative S E.cell.green)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ o : ℝ)
    {δ r s L C : ℝ} (hδ : 0 < δ) (lr : L ≤ r) (ls : L ≤ s) (d : ℕ) (a : Fin (2*d+1))
    (t : TwoHoleWeightW1)
    {U Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K} :
    let src := E.twoHoleLiftedSource hN g c R Z ζ (δ/2) d a
    let P := twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) t.exponents.1 t.exponents.2 δ 2)
    TopZeroChartJet (d := d) (d+1) C r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one (src z))) U →
    TopZeroChartJet (d := d) (d+1) C r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t (src z))) Y →
    ∀ (w : List (Fin (2*d+3))) (v : List (Fin 3)), w.length ≤ d+1 → v.length ≤ 2 →
      (fun z => P (U w v z)) =ᵐ[volume.restrict (ball (0 : Chart d) L)] Y w v := by
  intro src P wide tight w v hw hv
  let J := E.twoHolePhysicalSmoothMask c R δ
  obtain ⟨absorb,observe⟩ := E.mode_gate μ hμ c R Z ζ (o+ρ) hδ t
  have eq₃ : E.twoHoleDepthSmoothMask c R δ 3 = J := by
    rw [twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^3 = δ by ring]
  rw [eq₃,E.twoHoleWeightW1Mul_one] at wide
  have eq₂ : (fun z => E.twoHoleDepthSmoothMask c R δ 2
      (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t (src z))) = (fun z => P (src z)) := by
    funext z
    rw [twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^2 = 2*δ by ring]
    exact (observe _).symm
  rw [eq₂] at tight
  refine topZero_chart_words (wide.1.map_clm (P.restrictScalars ℝ)) tight.1
    isOpen_ball ?_ w v hw hw hv hv
  filter_upwards [topZero_chart_jet_ball wide lr ls, topZero_chart_jet_ball tight lr ls]
    with z left right
  exact (congrArg P left).trans ((absorb _).trans right.symm)

end ThermalCrystals.Ground.GroundCell
