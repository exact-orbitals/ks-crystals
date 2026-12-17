import ThermalCrystals.Ground.TheoremJTestedEqFormSection
import ThermalCrystals.Ground.TheoremJTestedEqFormSlice

/-! # The slice identity at almost every radius and receiver displacement

The slice identity `testedPair_harmonicCoeff` needs, at one radius `r` and receiver displacement
`y`, integrable sphere slices of the chart column `F` and of the carrier section `W`, and the
section identity `ev W = J₀ F` on almost every direction. All three hold for almost every `y` in
the ball of radius `ρ` and almost every radius `0 < r < ρ`: the cut-off chart column and `W` are
square integrable on `Phys × Phys`, the cutoffs equal one on the chart ball, and a null set of
the chart meets almost every sphere in a null set. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The chart column cut off by tag cutoffs is square integrable on `Phys × Phys`. -/
theorem memLp_chartColumn_cutoff (hN : 2 ≤ M.q * l ^ 3) (c R : Phys)
    (cut : FieldTagCutoffs (Λ.supercell l hl)) :
    MemLp (fun p : Phys × Phys =>
      (cut.χ (p.1 + c) * cut.η (p.2 + R)) • E.twoHoleChartColumn hN c R p) 2 volume := by
  have a := (twoTagChartLift_memLp (Λ.supercell l hl) cut.b cut.d cut.sx.continuous
    cut.sy.continuous cut.cx cut.cy cut.ix cut.iy (E.twoColumn_memLp hN)).comp_measurePreserving
    ((measurePreserving_add_right (volume : Measure Phys) c).prod
      (measurePreserving_add_right (volume : Measure Phys) R))
  refine a.ae_eq (.of_forall fun p => ?_)
  change (cut.χ (p.1 + c) * cut.η (p.2 + R)) • E.twoColumn hN
      (greenProjection (Λ.supercell l hl) (p.1 + c), greenProjection (Λ.supercell l hl) (p.2 + R)) =
    (cut.χ (p.1 + c) * cut.η (p.2 + R)) • E.twoColumn hN
      (greenProjection (Λ.supercell l hl) c + greenProjection (Λ.supercell l hl) p.1,
        greenProjection (Λ.supercell l hl) R + greenProjection (Λ.supercell l hl) p.2)
  rw [greenProjection_add, greenProjection_add, add_comm (greenProjection _ p.1),
    add_comm (greenProjection _ p.2)]

end GroundCell
end ThermalCrystals.Ground
