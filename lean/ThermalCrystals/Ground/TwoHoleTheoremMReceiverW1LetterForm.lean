import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterWork
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedGraph
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointFine

/-! # The actual twice-gated test and its single lower form term -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary GateKinetic Transport
open private seedMatrix seed_matrix_edge seed_matrix_action from
  ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedMatrix
open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green X Y σ C}
local notation "S" => Λ.supercell l hl

set_option maxHeartbeats 1100000 in
/-- In the first X work test only the positive-order term transfers
a gate to u. The zeroth form of v stays against both gates. Here
u,v are the X probes of the fine empty and [k] columns before ω. -/
theorem PhysicalSecondTagFields.m1_letter_form (F : PhysicalSecondTagFields Q a D B)
    (ha : 0 < a) (k : Fin 3) («ω» : Cutoff 3)
    (inside : tsupport (⇑«ω») ⊆ ball (0 : Phys) a)
    (u v : Column 3 Q.Carrier) (du : Fin 3 → Column 3 Q.Carrier)
    (weak : HasHilbertWeakGradientN u (fun i => du i))
    (read : ∀ᵐ y ∂volume, y ∈ tsupport (⇑«ω») → du k y = v y)
    {b : Rep n} (A : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ z, Q.evaluation (A z) = twoHoleColumnMult S b (Q.evaluation z))
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q.Carrier) :
    let q := jetColumn (fun y => ψ y • A θ)
    let W := A.compLpL 2 (volume : Measure Phys)
    let Ck := F.lp 1 (Fin.cons (yAxis k) Fin.elim0);
    -(∫ y, yTestDerivative k (⇑«ω» * ψ) y * inner ℝ (F.op 0 Fin.elim0 y (u y)) (A (A θ))) =
      inner ℝ (secondTagFormAction Ck (W (cutColumn «ω» u))) q +
      inner ℝ (secondTagFormAction (F.lp 0 Fin.elim0) (cutColumn «ω» v)) (W q) := by
  intro q W Ck
  have sub : tsupport (⇑«ω» * ψ) ⊆ tsupport (⇑«ω») := tsupport_mul_subset_left
  have diff : seedMatrix F 0 Fin.elim0 u (yTestDerivative k (⇑«ω» * ψ)) (A (A θ)) =
      -(seedMatrix F 1 (Fin.cons (yAxis k) Fin.elim0) u (⇑«ω» * ψ) (A (A θ)) +
        seedMatrix F 0 Fin.elim0 v (⇑«ω» * ψ) (A (A θ))) :=
    seed_matrix_edge F ha 0 Fin.elim0 u du weak k v
      («ω».contDiff.mul hs) hc.mul_left (sub.trans inside) (read.mono fun _ h hy => h (sub hy))
      (A (A θ))
  have acts z : ⇑(Q.evaluation (A z)) =ᵐ[columnMeasure' S n]
      fun x => (b x.2.2.2 : ℂ) * Q.evaluation z x := by
    rw [act]
    exact twoHoleColumnMult_ae ..
  have move : seedMatrix F 1 (Fin.cons (yAxis k) Fin.elim0) u (⇑«ω» * ψ) (A (A θ)) =
      inner ℝ (secondTagFormAction Ck (W (cutColumn «ω» u))) q :=
    (seed_matrix_action F 1 (Fin.cons (yAxis k) Fin.elim0) u «ω» hs hc A (A θ)).trans
      (secondTagFormAction_mask_pair _ A
        (F.lp_mask ha 1 (by decide) (Fin.cons (yAxis k) Fin.elim0) _ A acts) _ q)
  change -seedMatrix F 0 Fin.elim0 u (yTestDerivative k (⇑«ω» * ψ)) (A (A θ)) = _
  exact (congrArg Neg.neg diff).trans ((neg_neg _).trans
    (congrArg₂ (· + ·) move (seed_matrix_action F 0 Fin.elim0 v «ω» hs hc A (A θ))))

set_option maxHeartbeats 800000 in
/-- In m1_adjoint_bottom_sharp and m1_adjoint_energy_sharp choose
both test parameters equal to the twice-weighted test. The depth-three
observation fixes that image. Pair the depth-three source against it
by moving just one copy of the field gate, without squaring a source. -/
theorem m1_letter_gate_pair (Γ : GroundCell M l hl)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : TwoHoleWeightW1) :
    let P := twoHoleColumnMult S (Γ.twoHoleGateRep μ hμ c R Z ζ (o+ρ)
      t.exponents.1 t.exponents.2 δ 2)
    let J := Γ.twoHolePhysicalSmoothMask c R δ
    ∀ (v f : ColumnSpace' S (M.q*l^3-2)),
      P (P v) = J (P (P v)) ∧
      inner ℂ (P (P v)) (J f) = inner ℂ (P v) (P f) ∧
      inner ℂ (P (P v)) f = inner ℂ (P v) (P f) := by
  intro P J v f
  obtain ⟨absorb,observe⟩ := mode_gate Γ μ hμ c R Z ζ (o+ρ) hδ t
  have sym : P.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_twoHoleColumnMult S _)
  have fix (z) : P z = J (P z) := by
    refine (observe z).trans ?_
    exact (Γ.twoHolePhysicalSmoothMask_comp_of_two_le' c R hδ le_rfl
      (Γ.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t z)).symm.trans (congrArg J (observe z).symm)
  have once (z) : inner ℂ (P (P v)) z = inner ℂ (P v) (P z) := sym (P v) z
  exact ⟨fix _,(once (J f)).trans (congrArg (inner ℂ (P v)) (absorb f)),once f⟩

end ThermalCrystals.Ground.GroundCell
