import ThermalCrystals.Ground.PhysicalVaryingTagCutGround
import ThermalCrystals.Ground.TwoHoleTailWeights

/-! # The full field multiplier on the varying first-lift form -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic LiftRegularity
open private supportedTagCut_of_ims from ThermalCrystals.Ground.PhysicalVaryingTagCutGround
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

section
/-- A symmetric spectator multiplier need only preserve the form domain.
The IMS term uses its actual gradient, including the derivative of the weight. -/
theorem PhysicalSecondTagFields.firstLift_supported_mul
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {X Y : Cell}
    {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)
    (ha : 0 < a) (hD : 1 ≤ D) {g : Rep n} (G : FirstDerivatives S g)
    (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    {V : Set Phys} (mV : MeasurableSet V) (χ : Cutoff 3) (sub : tsupport χ ⊆ V) :
    SupportedTagCutEstimate Q.evaluation (physicalEvaluation_injective Q) mV (F.lp 0 Fin.elim0)
      (F.varyingDomain ha hD) χ ((twoHoleColumnMult S g).restrictScalars ℝ) (spectatorIMSMap S G) := by
  let P := (conormalSpectatorMap Q G symm).restrictScalars ℝ
  have compat : (Q.evaluation.restrictScalars ℝ).comp P =
      ((twoHoleColumnMult S g).restrictScalars ℝ).comp (Q.evaluation.restrictScalars ℝ) := by
    ext1 u
    exact conormalSpectatorMap_act Q G symm u
  apply supportedTagCut_of_ims _ _ _ _ _ χ sub P _ _ compat
  · intro u v
    exact congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S g)) u v)
  · exact (F.lp_mask_ims ha G symm P compat).mono fun _ eq z => (eq z).le
end

variable (Γ : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o δ : ℝ)

/-- Rung two with exactly one field power at the smeared observation radius. -/
theorem firstLift_field_gate_eq :
    twoHoleColumnMult S (Γ.twoHoleGateRep η hη c R Z ζ (o+ρ) 1 0 δ 2) =
      (Γ.twoHolePhysicalSmoothMask c R (2*δ)).comp
        (Γ.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .field) := by
  rw [← Γ.twoHoleDepthMask_comp_weight η hη]
  have depth : Γ.twoHoleDepthSmoothMask c R δ 2 = Γ.twoHolePhysicalSmoothMask c R (2*δ) := by
    unfold twoHoleDepthSmoothMask
    congr 1 <;> ring
  rw [depth] <;> rfl

/-- On a row killed by the double-width gate, the field-weighted gate vanishes too. -/
theorem firstLift_field_gate_zero (v : ColumnSpace' S (M.q*l^3-2))
    (hv : twoHoleSmoothMask S (M.q*l^3-2) (greenProjection S c) (greenProjection S R)
      (2*(δ/(l:ℝ))) v = 0) :
    twoHoleColumnMult S (Γ.twoHoleGateRep η hη c R Z ζ (o+ρ) 1 0 δ 2) v = 0 := by
  have h : Γ.twoHolePhysicalSmoothMask c R (2*δ) v = 0 := by
    unfold twoHolePhysicalSmoothMask
    rw [mul_div_assoc]
    exact hv
  rw [Γ.firstLift_field_gate_eq η hη, Γ.twoHolePhysicalSmoothMask_eq_columnMult]
  change ((twoHoleColumnMult S (twoHoleMaskRep (M := M) (hl := hl) c R (2*δ))).comp
    (Γ.twoHoleWeightMul η c R Z ζ (o+ρ) 1 0)) v = 0
  rw [Γ.twoHoleWeightMul_eq_columnMult η hη, ← twoHoleColumnMult_mul,
    mul_comm (twoHoleMaskRep (M := M) (hl := hl) c R (2*δ)) (Γ.twoHoleWeightRep η hη c R Z ζ (o+ρ) 1 0),
    twoHoleColumnMult_mul, ContinuousLinearMap.comp_apply,
    ← Γ.twoHolePhysicalSmoothMask_eq_columnMult, h, map_zero]

end ThermalCrystals.Ground.GroundCell
