module

public import ThermalCrystals.Ground.OneHoleJetRowChart
public import ThermalCrystals.Ground.OneHoleJetLiftForm
public import ThermalCrystals.Ground.OneHoleJetTailWeightedMass
public import ThermalCrystals.Ground.OneHoleTraceCount
public import ThermalCrystals.Ground.OneHoleFormTrace
public import ThermalCrystals.Ground.OneHoleChartWeightedMass

/-! The localization identity of the shifted one-tag form has gradient loss equal to half the
squared spectator derivatives of the multiplier. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier SpectatorSymbol
attribute [local instance] InnerProductSpace.complexToReal

section Cell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {z : Cell} {width shift : ℝ} (Q : E.OneHoleShiftedExteriorForm g z width shift)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The localization identity of the shifted exterior form retains the kinetic coefficient 1/2. -/
theorem oneHole_lift_cutoff_ims {gate : Rep n} (d : FirstDerivatives S gate)
    (sym : ∀ (π : Equiv.Perm (Fin n)) q, gate (q ∘ π) = gate q) (f : Q.Carrier) :
    ‖multForm Q d sym f‖ ^ 2 = inner ℝ f (multForm Q d sym (multForm Q d sym f)) +
      (1/2 : ℝ) * ∑ i, ∑ j, ‖columnMult S (d.d i j) (Q.evaluation f)‖ ^ 2 := by
  let κ := shift + oneHoleNuclearPart M l hl g z 0
  have pair (a b : Q.Carrier) : inner ℝ a b =
      (E.oneHoleShiftedFormPair g z κ 0 (Q.evaluation a) (Q.evaluation b)).re :=
    (real_inner_eq_re_inner ℂ a b).trans (congrArg Complex.re (Q.represents a b))
  have both (v : ColumnSpace S n) :
      inner ℂ (columnMult S gate v) (columnMult S gate v) =
        inner ℂ (columnMult S gate (columnMult S gate v)) v := by
    simp only [← columnMultCLM_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, columnMultCLM_adjoint]
  have ims := E.oneHoleRegularFormPair_cutoff_ims g z width (twoHoleSiteCharge M l hl z)
    0 d sym (Q.evaluation_mem f)
  rw [← real_inner_self_eq_norm_sq (multForm Q d sym f),
    ← real_inner_comm f (multForm Q d sym (multForm Q d sym f)), pair, pair]
  simp only [evaluation_multForm, GroundCell.oneHoleShiftedFormPair, Complex.add_re, both, ims]
  ring

end Cell

end ThermalCrystals.Ground
