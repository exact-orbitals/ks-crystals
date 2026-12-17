import ThermalCrystals.Ground.PhysicalSecondTagFlux
import ThermalCrystals.Ground.TwoHoleColumnIMS
import ThermalCrystals.Ground.LiftColumnTransport

/-! # A single action on the physical form domain

A fibre multiplier that intertwines evaluation acts on the full column.
All positive coefficient derivatives commute with that same action.
The tag mask and weight selection belong to the caller.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary LiftRegularity GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l num : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = num+2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {x y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ} {Q : E.NormingExteriorForm hn g x y σ C}

local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S num

/-- The root uses the plateau of the observation. The letter and pair
laws use the same action on the form domain, with its coefficient
commutation and its concrete multiplier on the fibre. -/
structure PhysicalLift (F : PhysicalSecondTagFields Q a D K)
    (J T W : H →L[ℝ] H) (O : Column 3 H →L[ℝ] Column 3 H) where
  rep : GateKinetic.Rep num
  action : Q.Carrier →L[ℝ] Q.Carrier
  fibre : (twoHoleColumnMult S rep).restrictScalars ℝ = T.comp W
  observe : O = ((twoHoleColumnMult S rep).restrictScalars ℝ).compLpL 2 (volume : Measure Phys)
  act : ∀ z, Q.evaluation (action z) = twoHoleColumnMult S rep (Q.evaluation z)
  commute :
    let L := (Q.evaluation.restrictScalars ℝ).compLpL 2 (volume : Measure Phys)
    L.comp (action.compLpL 2 volume) = O.comp L
  fixed : (J.compLpL 2 (volume : Measure Phys)).comp O = O
  factor : ∀ v, O v = T.compLpL 2 volume (W.compLpL 2 volume v)
  coeff : ∀ d : ℕ, 0 < d → ∀ dir : Fin d → Phys, ∀ᵐ t ∂volume, ∀ v z : Q.Carrier,
    inner ℝ (F.lp d dir t v) (action z) = inner ℝ (F.lp d dir t (action v)) z

/-- Lift the evaluation identity through the column and all positive
derivatives, using the same representative for both. -/
theorem physicalLiftOfAction (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a)
    (J₀ T W : H →L[ℝ] H) (O : Column 3 H →L[ℝ] Column 3 H)
    (factor : ∀ v, O v = T.compLpL 2 volume (W.compLpL 2 volume v))
    (fixed : (J₀.compLpL 2 (volume : Measure Phys)).comp O = O)
    (b : GateKinetic.Rep num) (A : Q.Carrier →L[ℝ] Q.Carrier)
    (cmp : (Q.evaluation.restrictScalars ℝ).comp A =
      ((twoHoleColumnMult S b).restrictScalars ℝ).comp (Q.evaluation.restrictScalars ℝ))
    (fibre : (twoHoleColumnMult S b).restrictScalars ℝ = T.comp W) :
    Nonempty (PhysicalLift F J₀ T W O) := by
  have observe : O = ((twoHoleColumnMult S b).restrictScalars ℝ).compLpL 2 (volume : Measure Phys) := by
    rw [fibre]
    exact ContinuousLinearMap.ext fun v => (factor v).trans (fiber_comp W T v)
  have act (z : Q.Carrier) : Q.evaluation (A z) = twoHoleColumnMult S b (Q.evaluation z) :=
    DFunLike.congr_fun cmp z
  refine ⟨⟨b, A, fibre, observe, act, ?_, fixed, factor, ?_⟩⟩
  · rw [observe]
    exact ContinuousLinearMap.ext fun z =>
      (ColumnTransport.intertwine (Q.evaluation.restrictScalars ℝ) A
        ((twoHoleColumnMult S b).restrictScalars ℝ) cmp z).symm
  · intro d hd dir
    have acts (v : Q.Carrier) : ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' S num]
        fun p => (b p.2.2.2 : ℂ) * Q.evaluation v p := by
      rw [act v]
      exact twoHoleColumnMult_ae b _
    exact F.lp_mask ha d hd dir (fun p => b p.2.2.2) A acts

end ThermalCrystals.Ground.ColdGain
