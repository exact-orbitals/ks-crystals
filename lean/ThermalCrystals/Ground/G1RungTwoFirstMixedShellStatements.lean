import ThermalCrystals.Ground.G1RungTwoPhysicalRowsStatements
import ThermalCrystals.Ground.G1ReceiverEulerShellStatements
import ThermalCrystals.Ground.G1MixedShellSuccessorStatements

/-! # The first mixed paid shell row on the original physical T2 witness -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport GateKinetic SpectatorSymbol

/-- The scalar symbol input for applying the dilation product rule on a
physical shell. These are estimates of the prescribed multipliers, not
additional derivative or domain assumptions on the 2B (`twoHole_conormal_tail_2B_statement`) column. -/
structure G1RungTwoShellPair (S : Lattice) (n : ℕ)
    (O Y : Set Phys) (B : ℝ) (b q : Phys × Phys → ColumnIndex' n → ℝ) : Prop where
  measurable_base : Measurable (fun e : (Phys × Phys) × ColumnIndex' n =>
    (O ×ˢ Y).indicator (fun z => b z e.2) e.1)
  measurable_next : Measurable (fun e : (Phys × Phys) × ColumnIndex' n =>
    (O ×ˢ Y).indicator (fun z => q z e.2) e.1)
  bounded : ∀ z ∈ O ×ˢ Y, BddSymbol (b z) ∧ BddSymbol (q z)
  cap : ∀ z ∈ O ×ˢ Y, ∀ p, |b z p| ≤ B ∧ |q z p| ≤ B
  matrix : ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
    (∀ a v : ColumnSpace' S n,
      ContDiffOn ℝ ∞ (fun x => (⟪a, spectatorMul' S n (b (x,y)) v⟫_ℂ).re) O) ∧
    (∀ x ∈ O, ∀ a v : ColumnSpace' S n,
      (⟪a, spectatorMul' S n (q (x,y)) v⟫_ℂ).re =
        fderiv ℝ (fun z => (⟪a, spectatorMul' S n (b (z,y)) v⟫_ℂ).re) x x)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

end GroundCell
end ThermalCrystals.Ground
