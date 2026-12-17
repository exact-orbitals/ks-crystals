import ThermalCrystals.GridSelectedGround
import ThermalCrystals.FixedTargetCoolingMoment

/-! Spectral resolution of the normalized real Γ ground selected on the grid. -/
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridMinimizer
open ThermalCrystals.Quotient ThermalCrystals.Uniqueness

/-- The same actual Γ orbital selected for this grid, expanded in each original fibre basis. -/
theorem canonical_ground_gap_hasSum {L : Lattice} {β : ℝ} {v ρ u : Cell → ℝ} {G i₀ : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hu : IsCanonicalGridGround R i₀ u) (κ : Fin 3 → ℝ) :
    HasSum (fun n => ((R.E κ).ε n - (R.E 0).ε i₀) *
      ‖inner2 ((R.E κ).φ n) (fun x => (u x : ℂ))‖^2) (L.kin κ 0) :=
  real_gamma_gap_hasSum (R.E κ) hu.2.2.2.1 hu.2.2.1

/-- The overlap weights of the same Γ orbital in every original fibre sum to one. -/
theorem canonical_ground_overlap_hasSum {L : Lattice} {β : ℝ} {v ρ u : Cell → ℝ} {G i₀ : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hu : IsCanonicalGridGround R i₀ u) (κ : Fin 3 → ℝ) :
    HasSum (fun n => ‖inner2 ((R.E κ).φ n) (fun x => (u x : ℂ))‖^2) 1 := by
  have h := canonical_parseval (R.E κ) hu.2.2.2.1.1.1.1
  rw [inner2_self_re hu.2.2.2.1.1.1.1] at h
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs,hu.2.2.1] using h

end ThermalCrystals.GridMinimizer
