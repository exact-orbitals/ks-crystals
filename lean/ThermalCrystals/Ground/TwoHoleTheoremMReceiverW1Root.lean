import ThermalCrystals.Ground.LiftSignedRows
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

/-! # The empty X word of the weighted receiver estimate -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

universe u
namespace ThermalCrystals.Ground.LiftRegularity
open private m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

variable {n p : ℕ} {H Q : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance m1RootInner (I : Q →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

/-- The price distinguishes the root from a positive X order. The
ordinary source needs at most p steps for every word of length ≤ p+1. -/
def m1ReceiverPrice (D : ℝ) (g s u l : List (Fin n) → ℝ) : List (Fin n) → ℝ :=
  fun a => Real.sqrt D * signedGraphCost g s (u []) l a

end ThermalCrystals.Ground.LiftRegularity
