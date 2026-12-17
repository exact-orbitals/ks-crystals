import ThermalCrystals.Ground.GenericMultiplierTagDerivatives
import ThermalCrystals.Ground.ColumnChartGradient

/-!
# Chart gradients of the two-tag ground column

Specialise the two H¹ family laws to the energy levels of the ground cell.
The gradient columns below record which tag is differentiated.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary
open SharedWard

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "NN" => M.q * l ^ 3

/-- The two-tag column of the tag gradient `∂_{x,a}` (first tag). -/
def twoColumnGradFirst (hN : 2 ≤ NN) (a : Fin 3) : Cell × Cell → ColumnSpace' S (NN - 2) :=
  E.twoLevelColumn hN fun k =>
    hardySectorGradient S (E.cell.ψ k) (tagSlotFirst (n := NN - 2) (by omega)) a

/-- The two-tag column of the tag gradient `∂_{y,a}` (second tag). -/
def twoColumnGradSecond (hN : 2 ≤ NN) (a : Fin 3) : Cell × Cell → ColumnSpace' S (NN - 2) :=
  E.twoLevelColumn hN fun k =>
    hardySectorGradient S (E.cell.ψ k) (tagSlotSecond (n := NN - 2) (by omega)) a

theorem twoColumnGradFirst_memLp (hN : 2 ≤ NN) (a : Fin 3) :
    MemLp (E.twoColumnGradFirst hN a) 2 ((cellMeasure S).prod (cellMeasure S)) :=
  E.twoLevelColumn_memLp hN _

theorem twoColumnGradSecond_memLp (hN : 2 ≤ NN) (a : Fin 3) :
    MemLp (E.twoColumnGradSecond hN a) 2 ((cellMeasure S).prod (cellMeasure S)) :=
  E.twoLevelColumn_memLp hN _

/-- **Product chart, x-gradient.** For chart cutoffs `χ` (in `x`) and `ψ` (in `y`) and almost
every physical `y`, `x ↦ χ(x) ψ(y) F₂(lift x, lift y)` has the product-rule Hilbert weak
gradient in `x`. -/
theorem twoColumn_productChart_weakGradient_first (hN : 2 ≤ NN) (b b' : Fin 3 → ℝ)
    (χ ψ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (inside' : tsupport ψ ⊆ hardyChartRegion (Λ.supercell l hl) b') :
    ∀ᵐ y ∂(volume : Measure Phys),
      HasHilbertWeakGradient
        (fun x => (χ x * ψ y) • E.twoColumn hN ((Λ.supercell l hl).lift id x,
          (Λ.supercell l hl).lift id y))
        (fun a x => (gradient χ x a * ψ y) • E.twoColumn hN ((Λ.supercell l hl).lift id x,
            (Λ.supercell l hl).lift id y) +
          (χ x * ψ y) • E.twoColumnGradFirst hN a ((Λ.supercell l hl).lift id x,
            (Λ.supercell l hl).lift id y)) :=
  E.family_productChart_first hN E.cell.ψ (fun k => (E.cell.graph k).memH1)
    b b' χ ψ smooth compact inside inside'

/-- **Product chart, y-gradient.** -/
theorem twoColumn_productChart_weakGradient_second (hN : 2 ≤ NN) (b b' : Fin 3 → ℝ)
    (χ ψ : Phys → ℝ) (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (inside' : tsupport ψ ⊆ hardyChartRegion (Λ.supercell l hl) b') :
    ∀ᵐ x ∂(volume : Measure Phys),
      HasHilbertWeakGradient
        (fun y => (χ x * ψ y) • E.twoColumn hN ((Λ.supercell l hl).lift id x,
          (Λ.supercell l hl).lift id y))
        (fun a y => (χ x * gradient ψ y a) • E.twoColumn hN ((Λ.supercell l hl).lift id x,
            (Λ.supercell l hl).lift id y) +
          (χ x * ψ y) • E.twoColumnGradSecond hN a ((Λ.supercell l hl).lift id x,
            (Λ.supercell l hl).lift id y)) :=
  E.family_productChart_second hN E.cell.ψ (fun k => (E.cell.graph k).memH1)
    b b' χ ψ smooth compact inside inside'

end GroundCell
end ThermalCrystals.Ground
