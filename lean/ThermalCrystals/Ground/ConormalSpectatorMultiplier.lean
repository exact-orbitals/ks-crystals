module

public import ThermalCrystals.Ground.NormingExteriorForm
public import ThermalCrystals.Ground.TwoHoleFormChart
public import ThermalCrystals.Ground.TwoHoleMultiplierJets
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import ThermalCrystals.Ground.NormingFormMultiplier
public import ThermalCrystals.Ground.AngularSpectatorMultiplier
public import ThermalCrystals.Ground.ConormalSpectatorMask
public import ThermalCrystals.Ground.AngularChartAction

/-! Real spectator multiplication preserves the exterior H¹ form space. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open Interacting SmoothMultiplier ColumnRegularity TransverseDomain LiftRegularity
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "L" => Λ.supercell l hl

/-- Real spectator multiplication acting on the exterior H¹ form space. -/
def conormalSpectatorMap {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q) :
    Q.Carrier →L[ℂ] Q.Carrier :=
  (lift_twoHole_spectator Q.evaluation Q.evaluation_injective Q.mem_domain_iff d sg).choose

/-- The lifted spectator map acts by multiplication on the evaluated column. -/
theorem conormalSpectatorMap_act {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (u : Q.Carrier) : Q.evaluation (conormalSpectatorMap Q d sg u)=twoHoleColumnMult L g (Q.evaluation u) :=
  (lift_twoHole_spectator Q.evaluation Q.evaluation_injective Q.mem_domain_iff d sg).choose_spec u

end ThermalCrystals.Ground.GroundCell
