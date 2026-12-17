import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Actions
import ThermalCrystals.Ground.ColdSignedCountGate
import ThermalCrystals.Ground.ColdWeightAction
import ThermalCrystals.Ground.ColdPhysicalMask

/-! # One physical weight lift for all positive form derivatives

The depth-two observation determines the form lift. The wider
multiplier that pays for the localization loss does not enter.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic LiftRegularity GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

section
variable {Λ : Lattice} {M : NeutralMotif Λ} {l num : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = num+2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {x y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ} {Q : E.NormingExteriorForm hn g x y σ C}

local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S num

/-- A single form lift works for every observation factored through the
outer mask and the weighted action. The lift includes the plateau law. -/
def LiftsObservations (F : PhysicalSecondTagFields Q a D K) (J T W : H →L[ℝ] H) : Prop :=
  ∀ O : Column 3 H →L[ℝ] Column 3 H,
    (∀ v, O v = T.compLpL 2 volume (W.compLpL 2 volume v)) →
    Nonempty (PhysicalLift F J T W O)
end

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
variable {hn : M.q*l^3 = (M.q*l^3-2)+2}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {x y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ} {Q : E.NormingExteriorForm hn g x y σ C}
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ)

local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^3-2)
local notation "H" => ColumnSpace' S n

include ha hμ hδ

/-- Select the depth-two representative and its form action once for the
ordered seed, before testing any of its words. -/
theorem physicalWeightLiftRep (w : TwoHoleWeightW1) :
    let J₀ := physicalMask E c R δ
    let T := physicalMask E c R (2*δ)
    let W := ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ o w)).restrictScalars ℝ
    LiftsObservations F J₀ T W := by
  intro J₀ T W O factor
  have fixed := physicalObservationFixed E c R hδ O
    (W.compLpL 2 (volume : Measure Phys)) factor
  let b := E.twoHoleGateRep μ hμ c R Z ζ o w.exponents.1 w.exponents.2 δ 2
  let J := (twoHoleColumnMult S b).restrictScalars ℝ
  obtain ⟨A, cmp⟩ := m1_weight_lift Q
    (E.twoHoleGateFirst μ hμ c R Z ζ o w.exponents.1 w.exponents.2 δ 2)
    (E.twoHoleGateRep_perm μ hμ c R Z ζ o w.exponents.1 w.exponents.2 δ 2)
  have fibre : J = T.comp W := ContinuousLinearMap.ext fun z =>
    (E.m1_gate_actions μ hμ c R Z ζ o hδ w).1 z
  exact physicalLiftOfAction F ha J₀ T W O factor fixed b A cmp fibre

end ThermalCrystals.Ground.ColdGain
