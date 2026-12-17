import ThermalCrystals.Ground.CrossRadiusBelow
import ThermalCrystals.Ground.CrossRadiusIntegrated

/-!
# Cross-radius item (c-below), unconditional on (b)

(b) is proved from the derivative bound (a) in `crossRadiusIntegrated_holds`, so the positive
bounded limit of the normalized mass needs no named hypothesis beyond the premises of the statement.
-/

noncomputable section

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

/-- **Cross-radius item (c-below).** The positive bounded limit of the normalized mass. -/
theorem crossRadiusALimit_holds {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) :
    crossRadiusALimit_statement G n c ρ K m η :=
  crossRadiusALimit_of_integrated (crossRadiusIntegrated_holds G n c ρ K m η)

end ThermalCrystals.Ground
