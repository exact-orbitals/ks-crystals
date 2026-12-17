import ThermalCrystals.Ground.ColdKatoBoundary
import ThermalCrystals.Ground.ColdPhysicalLimit
import ThermalCrystals.Ground.ColdWeightedRow
import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.PeriodicGreenSymbol
import ThermalCrystals.Ground.GroundWardForceObservable
import ThermalCrystals.Ground.GroundWardForceStress
import ThermalCrystals.Ground.GroundWardForceBalance
import ThermalCrystals.Ground.GroundWardForcePair
import ThermalCrystals.Ground.GroundWardForceShort
import ThermalCrystals.Ground.GroundWardForceLong
import ThermalCrystals.Ground.GroundWardForce
import ThermalCrystals.Ground.CoolingBottomBoxClosure

/-!
# The cold boundary from ground contact

First prove the boundary for every periodic Green kernel. The existence
statement then needs only a ground limit and a choice of kernel.
-/

open MeasureTheory

namespace ThermalCrystals.Ground

/-- The boundary holds for every periodic Green kernel. -/
theorem contactOnly_coldRow_allGreen {Λ : Lattice} (M : NeutralMotif Λ) (contact : GroundContact M)
    {green : Cell → ℝ} (hgreen : IsPeriodicGreen Λ green) : ColdCrystalBoundary M green := by
  obtain ⟨-, -, hess, major⟩ := groundRowInputs_of_physical_count (groundCountExpMoment_physical M)
  exact coldCrystalBoundary_of_contact_cooling_ward M contact hgreen
    (fixedTargetCoolingBound_row Λ M.q)
    (groundSignedWardEstimates_of_hessian_and_shortMajorant (groundCountExpMoment_physical M)
      hess major hgreen)

/-- The ground-state statement from contact alone: an actual finite ground limit exists, and from `GroundContact M`
alone the exact `ColdCrystalBoundary` holds for a periodic Green kernel. -/
theorem contactOnly_coldRow {Λ : Lattice} (M : NeutralMotif Λ) (contact : GroundContact M) :
    (∃ ν : Measure Cell, IsFiniteMeasure ν ∧ ∃ G : GroundSequence M, G.Converges ν) ∧
    ∃ green : Cell → ℝ, IsPeriodicGreen Λ green ∧ ColdCrystalBoundary M green := by
  refine ⟨exists_physicalGroundLimit M, ?_⟩
  obtain ⟨green, hgreen, -, -⟩ := periodicGreen_exists Λ
  exact ⟨green, hgreen, contactOnly_coldRow_allGreen M contact hgreen⟩

end ThermalCrystals.Ground
