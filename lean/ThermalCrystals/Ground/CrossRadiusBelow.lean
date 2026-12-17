import ThermalCrystals.Ground.CrossRadiusUpper
import ThermalCrystals.Ground.CrossRadiusAssembly

/-!
# Cross-radius item (c-below): the positive limit of `A` from the integrated bound (b)
-/

noncomputable section

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

/-- **Cross-radius item (c-below).** The positive bounded limit of the normalized mass follows from the integrated
bound (b), taken as a named hypothesis, together with the proved upper comparison (c-above). -/
theorem crossRadiusALimit_of_integrated {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (hint : crossRadiusIntegrated_statement G n c ρ K m η) :
    crossRadiusALimit_statement G n c ρ K m η :=
  crossRadius_A_limit_of_statements (crossRadiusABove G) hint

end ThermalCrystals.Ground
