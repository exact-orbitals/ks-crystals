import ThermalCrystals.Ground.TwoHoleTailAssemblyXStep
import ThermalCrystals.Ground.GenericAngularTailLimits

/-!
# Export of the engine bounds: δ → 0 and shells

The engine bounds per-pad infima of section energies at a regularization `δ`. The 2B (`twoHole_conormal_tail_2B_statement`) statement
needs plain weighted integrals with the unregularized weight `r^{-a}`.

* `exists_section_le_of_secEnergy`: a nonempty per-pad section set with infimum at most `E` has a
  section with energy at most `E + 1`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- A nonempty per-pad section set whose infimum is at most `E` has a section with energy at most
`E + 1`. -/
theorem exists_section_le_of_secEnergy {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ} {A : AngularEnergyFibre H Q ny}
    {k : ℕ} {a δ : ℝ} {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ} {form : Phys → Q} {E : ℝ}
    (ne : (secEnergySet A k a δ u J χ form).Nonempty) (hE : secEnergy A k a δ u J χ form ≤ E) :
    ∃ D : AngularEnergySection A k a δ, D.u = u ∧ D.J = J ∧ D.χ = χ ∧ D.formRep =ᵐ[μ] form ∧
      D.energy ≤ E + 1 := by
  obtain ⟨D, h1, h2, h3, h4, h5⟩ := exists_secEnergy_lt ne one_pos
  exact ⟨D, h1, h2, h3, h4, by linarith⟩

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {n : ℕ}

end ThermalCrystals.Ground.ColumnEngine
