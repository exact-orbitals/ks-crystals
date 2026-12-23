module

public import ThermalCrystals.GibbsFarFieldCollar
public import ThermalCrystals.SpectatorOneBodyHardy
public import ThermalCrystals.CountCalibratedNuclearField
public import ThermalCrystals.CountCalibratedEntropy

/-!
# The insertion bound for the electrons with spin in a given set

The electron that is transferred is chosen among these electrons and keeps its spin, so the
density that is read near a point is theirs. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {β : ℝ}

/-- The mean cost of moving an electron in the Gibbs state is bounded uniformly in the supercell. -/
theorem collarRelocationCost (M : NeutralMotif Λ) (hβ : 0 < β) : CollarRelocationCost Λ M β :=
  collarRelocationCost_of_pieces M (collarNearPairCost M hβ)
    (collarFarFieldCost M hβ)
    (collarNuclearRemovalCost_of_hardy M (collarOneBodyHardy M hβ))
    (collarNuclearInsertCost M β)

/-- The high-transfer tail for every neutral crystal at positive temperature. -/
theorem collarDampedHighTransferTail (M : NeutralMotif Λ) (hβ : 0 < β) :
    CollarDampedHighTransferTail Λ M β :=
  collarDampedHighTransferTail_of_graphEstimate M
    (collarDampedGraphEstimate_of_residual M (collarDampedResidualEstimate_of_commutators M
      (collarSpectatorCommutatorBound_of_weyl M hβ)
      (collarCoulombCommutatorBound_of_relocation M (collarRelocationCost M hβ))))

/-- **The insertion bound for the electrons with spin in `S`**, for every neutral crystal at
positive temperature. -/
theorem insertionBound (M : NeutralMotif Λ) (hβ : 0 < β) (S : Finset (Fin 2)) :
    InsertionBound Λ M β S :=
  insertionBound_of_highTransferTail M hβ
    (collarDampedHighTransferTail M hβ) S

end ThermalCrystals.Interacting
