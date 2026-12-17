import ThermalCrystals.PhysicalSpectatorCoulombAssembly
import ThermalCrystals.SharedWardShortPairAssembly
import ThermalCrystals.NewtonShellLaw
import ThermalCrystals.NewtonPoint

/-!
# Warm lattice: the floor and the Ward passage with the Euclidean premises discharged

The library premises `NewtonEnclosedMassLaw`, `NewtonPotentialPoisson`, `HarmonicWeylLaw`
and `SpectatorInterpolation` are all proved (`newtonEnclosedMassLaw`,
`euclidean_newton_poisson`, `harmonicWeylLaw`, `spectatorInterpolation`). The two
theorems below restate the warm floor and the Gibbs–Ward passage with those premises
removed, so that their hypotheses are exactly the open physical estimates of our own:

* floor: `CollarRelocationCost`;
* passage: the floor's `CollarRelocationCost`, the uniform exponential count moment
  `GibbsCountExpMoment`, the canonical shell transfer `TaggedShellTransfer` and the
  short-force majorant `UniformShortForceMajorant`.
-/

namespace ThermalCrystals.PhysicalBoundary

/-- The warm positive-density floor for every physical Gibbs cell family at fixed `β > 0`,
from the collar relocation cost alone. -/
theorem eventualSpectatorReadouts_physical {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hcost : CollarRelocationCost Λ M β) :
    EventualSpectatorReadouts Λ M β :=
  eventualSpectatorReadouts_of_relocationCost M hβ newtonEnclosedMassLaw euclidean_newton_poisson
    harmonicWeylLaw hcost

/-- The signed Gibbs–Ward passage for every specified subsequence, from the open physical
estimates only. -/
theorem gibbsWardPassage_physical {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (hcost : CollarRelocationCost Λ M β)
    (moment : GibbsCountExpMoment Λ M β) (transfer : TaggedShellTransfer Λ M β)
    (major : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile →
      UniformShortForceMajorant Λ M β η) :
    GibbsWardPassage Λ M β :=
  gibbsWardPassage_of_shellTransfer_and_shortMajorant hβ newtonEnclosedMassLaw
    (eventualSpectatorReadouts_physical M hβ hcost) moment transfer major

end ThermalCrystals.PhysicalBoundary
