import ThermalCrystals.Ground.TwoHoleTailLadder
import ThermalCrystals.Ground.PhysicalConormalFlexibleCut
import ThermalCrystals.Ground.TwoHoleTailPads

/-!
# Pad families for the stage ladder

`gate_pad_abs_le`: the rung gates are nested; each is below the next, whose count weight is half
a power heavier.

-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open ColumnEngine ColumnEngine.ConormalInteriorStep

namespace GroundCell


/-- The rung gates are nested: each is below the next, whose count weight is half a power
heavier. -/
theorem gate_pad_abs_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (Z ζ r_obs p q δ : ℝ)
    (hδ : 0 < δ) (j : ℕ) (q' : SectorConfig (M.q * l ^ 3 - 2)) :
    |E.twoHoleGateRep η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δ j q'| ≤
      1 * |E.twoHoleGateRep η hη c R Z ζ r_obs p (q + ((j+1:ℕ):ℝ)/2) δ (j+1) q'| := by
  have ex : q + (j:ℝ)/2 + 1/2 = q + ((j+1:ℕ):ℝ)/2 := by push_cast; ring
  have b := twoHoleGateRep_abs_le_next E η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δ hδ j q'
  rwa [ex] at b

end GroundCell

end ThermalCrystals.Ground
