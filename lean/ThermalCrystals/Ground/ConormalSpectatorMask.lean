module

public import ThermalCrystals.Ground.JointPotential
public import ThermalCrystals.Ground.AngularGaugedPlateau
public import ThermalCrystals.Ground.TwoTagExteriorCutoff

/-! The localization identity for the complex spectator form. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open Interacting SmoothMultiplier
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "S" => Λ.supercell l hl
local notation "P" => Phys × Phys

private theorem complex_form_conj (z : P) (u v : Q.Carrier) :
    conj (referenceChartPair Q u v z)=referenceChartPair Q v u z :=
  columnForm_conj _ _ _ _

/-- The exact complex shifted form has the spectator localization loss, in the same
kinetic normalization as the Cartesian angular chart. -/
theorem referenceChartPair_ims {a : Rep n} (A : FirstDerivatives S a)
    (symm : ∀ (π : Equiv.Perm (Fin n)) q, a (q ∘ π)=a q)
    (T : Q.Carrier →L[ℂ] Q.Carrier) (act : ∀ u, Q.evaluation (T u)=twoHoleColumnMult S a (Q.evaluation u))
    (z : P) (u : Q.Carrier) :
    (referenceChartPair Q (T u) (T u) z).re = (referenceChartPair Q (T (T u)) u z).re+
      (∑ i, ∑ j, ‖twoHoleColumnMult S (A.d i j) (Q.evaluation u)‖^2)/2 := by
  rw [←complex_form_conj z u,Complex.conj_re]
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  have du : TwoHoleFormDomain X Y δ (Q.evaluation u) := (Q.mem_domain_iff _).mpr ⟨_,rfl⟩
  have h := Γ.twoHoleRegularForm_ims hN gr Z ζ z.1 z.2 du A symm
  rw [referenceChartPair,twoHoleShiftedFormPair_self,act]
  unfold referenceChartPair twoHoleShiftedFormPair
  simp only [act,Complex.add_re,Complex.re_ofReal_mul]
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_twoHoleColumnMult S a)
  have innerEq := congrArg Complex.re (sym (Q.evaluation u) (twoHoleColumnMult S a (Q.evaluation u)))
  change (inner ℂ (twoHoleColumnMult S a (Q.evaluation u)) _).re=_ at innerEq
  rw [show (inner ℂ (twoHoleColumnMult S a (Q.evaluation u)) _).re=‖twoHoleColumnMult S a (Q.evaluation u)‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at innerEq
  dsimp only at h
  dsimp only [Z,ζ] at h
  change ‖twoHoleColumnMult S a (Q.evaluation u)‖^2 = (inner ℂ (Q.evaluation u) (twoHoleColumnMult S a (twoHoleColumnMult S a (Q.evaluation u)))).re at innerEq
  rw [h,innerEq]
  ring

end ThermalCrystals.Ground.GroundCell
