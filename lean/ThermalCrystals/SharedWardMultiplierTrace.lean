import ThermalCrystals.SharedWardNuclearMode
import ThermalCrystals.GibbsShortRangeSlices

/-! A folded spatial L² test acts on the complete physical Gibbs ensemble.
Its canonical squared norm is exactly its squared norm under the original
primitive measure. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

def GibbsCell.foldedTestColumn (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (t : ℕ) (i : Fin N) : SpaceSpinL2 (L.supercell l hl) N :=
  (B.folded_complex_multiplier_column cap hf t i).toLp _

theorem GibbsCell.foldedTestColumn_ae (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (t : ℕ) (i : Fin N) :
    (B.foldedTestColumn cap hf t i : SectorConfig N → ℂ) =ᵐ[fermionConfigMeasure (L.supercell l hl) N]
      fun x => f (l • (x i).1)*B.ψ t x :=
  (B.folded_complex_multiplier_column cap hf t i).coeFn_toLp

/-- The complete sum has exactly one power of the inverse number of cells.
The test is allowed to be unbounded, including when it contains a pole. -/
theorem GibbsCell.folded_test_column_energy (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ * (canonicalGibbs B.levels t *
      ∑ i, ‖B.foldedTestColumn cap hf t i‖^2)) (∫ y, ‖f y‖^2 ∂B.primitiveMeasure) := by
  let S := L.supercell l hl
  let h (x : Cell) := ‖f x‖^2
  have ih : Integrable h μcell := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have ip : Integrable h B.primitiveMeasure :=
    (ih.smul_measure (c:=ENNReal.ofReal L.vol) ENNReal.ofReal_ne_top).of_measure_le_smul
      ENNReal.ofReal_ne_top (B.primitiveMeasure_le_of_ceiling cap)
  apply (B.canonical_folded_observable ih.1 ip).congr_fun
  intro t
  change _ * (_ * _) = _ * (_ * _)
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← sector_norm_square S]
  exact integral_congr_ae ((B.foldedTestColumn_ae cap hf t i).mono fun x hx => by
    simp only [hx,norm_mul,mul_pow,smul_eq_mul,h]
    ring)

end ThermalCrystals.PhysicalBoundary
