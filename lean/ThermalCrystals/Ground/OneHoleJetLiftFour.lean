import ThermalCrystals.Ground.OneHoleJetLiftThirdPaid
import ThermalCrystals.Ground.OneHoleJetLiftThree

/-! # Weighted H⁴ lift from the three physical graph levels -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private read_powered_quarter from ThermalCrystals.Ground.OneHoleJetLiftTwo
open private cut_budget_three from ThermalCrystals.Ground.OneHoleJetLiftThree
open private restrict_mode from ThermalCrystals.Ground.OneHoleJetLiftCommon
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

/-- Extract the ambient Sobolev jet from any family of paid energy rows. -/
theorem oneHole_energy_rows_extract {n : ℕ} {F : Type*} {H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (hI : ∀ v, ‖I v‖ ≤ ‖v‖) (T : H →L[ℝ] H) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (K : H →L[ℝ] H) (w : energyGraph n I) (φ : Cutoff n) {s : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (rows : OneHoleEnergyRows s I K w φ B) :
    ∃ J : List (Fin n) → Space n → H, IsHilbertSobolevJet (s+1) J ∧
      hilbertJetNormSq J (s+1) ≤ oneHoleEnergyJetBudget n s B ∧
      J [] = fun x => T (cutColumn φ (K.compLpL 2 volume (energyValue I w)) x) := by
  obtain ⟨u,ev,phys,paid⟩ := rows
  obtain ⟨jet,cost⟩ := oneHole_energy_jet_extract I hI T hT s u phys hB paid
  refine ⟨_,jet,cost,?_⟩
  change (fun x => T (energyValue I (u []) x)) = _
  rw [ev]

end LiftRegularity

end ThermalCrystals.Ground
