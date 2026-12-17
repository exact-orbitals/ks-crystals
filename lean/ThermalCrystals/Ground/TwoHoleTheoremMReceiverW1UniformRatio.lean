import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate

/-! # Change the field test to any first-level weight on a fixed cell -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic LiftRegularity
open private m1_lift_weight from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate
open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S n

/-- The ratio has exponents (p-1,q). Its only denominator is the
strictly positive field. Both compositions leave the mask intact. -/
theorem m1_weight_ratio_mul (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o σ : ℝ) (wt : TwoHoleWeightW1) :
    let V := E.twoHoleWeightMul μ c R Z ζ o (wt.exponents.1-1) wt.exponents.2
    let W := fun w => (E.twoHolePhysicalSmoothMask c R σ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ o w)
    V.comp (W .field) = W wt ∧ (W .field).comp V = W wt := by
  intro V W
  let F := E.twoHoleWeightRep μ hμ c R Z ζ o 1 0
  let G := E.twoHoleWeightRep μ hμ c R Z ζ o wt.exponents.1 wt.exponents.2
  let U := E.twoHoleWeightRep μ hμ c R Z ζ o (wt.exponents.1-1) wt.exponents.2
  let B := twoHoleMaskRep (M := M) (hl := hl) c R σ
  have product : F * U = G := by
    apply ContinuousMap.ext
    intro z
    let y := fun i => (z i).1
    let a := E.twoHoleFieldFn μ c R Z ζ o y
    let b := twoHoleCountFn (M := M) (hl := hl) c R y
    have ha : 0 < a := zero_lt_one.trans_le (E.one_le_twoHoleFieldFn μ c R Z ζ o y)
    change (a ^ (1:ℝ) * b ^ (0:ℝ)) * (a ^ (wt.exponents.1-1) * b ^ wt.exponents.2) =
      a ^ wt.exponents.1 * b ^ wt.exponents.2
    rw [Real.rpow_zero,mul_one,← mul_assoc,← Real.rpow_add ha,show 1+(wt.exponents.1-1) = wt.exponents.1 by ring]
  have left : U * (B * F) = B * G := by rw [← product]; ac_rfl
  have right : B * F * U = B * G := by rw [mul_assoc,product]
  have act (w : TwoHoleWeightW1) : W w = twoHoleColumnMult S
      (B * E.twoHoleWeightRep μ hμ c R Z ζ o w.exponents.1 w.exponents.2) := by
    unfold W
    rw [E.twoHolePhysicalSmoothMask_eq_columnMult,twoHoleColumnMult_mul] <;> rfl
  rw [act .field,act wt]
  change (twoHoleColumnMult S U).comp (twoHoleColumnMult S (B * F)) =
      twoHoleColumnMult S (B * G) ∧
    (twoHoleColumnMult S (B * F)).comp (twoHoleColumnMult S U) = twoHoleColumnMult S (B * G)
  rw [← twoHoleColumnMult_mul,← twoHoleColumnMult_mul,left,right]
  exact ⟨rfl,rfl⟩

/-- The quotient lifts on this cell. Its norm is absent from the two
wide identities and the once-gated sharp source readout. -/
theorem m1_weight_ratio (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ C : ℝ} (hδ : 0 < δ) (wt : TwoHoleWeightW1)
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative S E.cell.green}
    (Q : E.NormingExteriorForm hn g (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C) :
    let I := Q.evaluation.restrictScalars ℝ
    let W := fun w => ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ o w)).restrictScalars ℝ
    let P := fun w : TwoHoleWeightW1 => (twoHoleColumnMult S
      (E.twoHoleGateRep μ hμ c R Z ζ o w.exponents.1 w.exponents.2 δ 2)).restrictScalars ℝ
    ∃ (V : K →L[ℝ] K) (A : Q.Carrier →L[ℝ] Q.Carrier),
      I.comp A = V.comp I ∧ V.comp (W .field) = W wt ∧ (W .field).comp V = W wt ∧
      ∀ x : K, V (P .field x) = P wt x := by
  intro I W P
  let V := (E.twoHoleWeightMul μ c R Z ζ o (wt.exponents.1-1) wt.exponents.2).restrictScalars ℝ
  obtain ⟨A,act⟩ := m1_lift_weight Q
    (SpectatorSymbol.first (E.twoHoleWeightFn_smooth μ hμ c R Z ζ o (wt.exponents.1-1) wt.exponents.2))
    (E.twoHoleWeightRep_perm μ hμ c R Z ζ o (wt.exponents.1-1) wt.exponents.2)
  obtain ⟨left,right⟩ := E.m1_weight_ratio_mul μ hμ c R Z ζ o δ wt
  refine ⟨V,A,act,ContinuousLinearMap.ext (fun v => DFunLike.congr_fun left v),
    ContinuousLinearMap.ext (fun v => DFunLike.congr_fun right v),?_⟩
  intro x
  have f := (mode_gate E μ hμ c R Z ζ o hδ .field).2 x
  have e := (mode_gate E μ hμ c R Z ζ o hδ wt).2 x
  exact (congrArg V f).trans ((DFunLike.congr_fun
    (E.m1_weight_ratio_mul μ hμ c R Z ζ o (2*δ) wt).1 x).trans e.symm)

end ThermalCrystals.Ground.GroundCell
