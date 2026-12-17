import ThermalCrystals.PhysicalSlaterPotential
import ThermalCrystals.GibbsKineticHeatTrace

/-! # Extensive physical field energy from the remaining stability estimate -/
noncomputable section
open MeasureTheory
namespace ThermalCrystals.PhysicalBoundary

/-- The sole physical estimate used here is the per-eigenstate short-range
stability bound. The trace trial and partition function are the actual ones
for the prescribed motif, temperature, and spin trace. The same clamped
shift is used in both comparisons and may depend on the supercell. -/
theorem canonical_field_of_short_range {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (K₀ : ℝ) (c : ∀ l : ℕ, 1 ≤ l → ℝ)
    (stability : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) n,
      c l hl + a*B.levelKineticEnergy n + B.levelDirichletEnergy η n - K₀*(l:ℝ)^3 ≤
        B.levels.energy n+c l hl) :
    ∃ C : ℝ, ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl))/(8*Real.pi) ≤
        C*(l:ℝ)^3 := by
  obtain ⟨K₁,trial⟩ := physical_trial_partition M
  obtain ⟨A,_,heat⟩ := canonical_field_of_stability_trial Λ hβ ha
  exact ⟨K₀+K₁+A,fun l hl B => heat M l hl B η (c l hl) K₀ K₁ (stability l hl B)
    (trial l hl β hβ B (c l hl))⟩

end ThermalCrystals.PhysicalBoundary
