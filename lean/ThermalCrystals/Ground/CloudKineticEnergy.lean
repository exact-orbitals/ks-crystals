module

public import ThermalCrystals.Ground.SpreadEnergy

/-! # The kinetic energy of the clouds -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open Interacting Crowding RadialCountCutoff
variable {Λ : Lattice} {W : ℝ}

/-- The kinetic energy of the orbitals of the spread electrons is at most `C K² / r²` per unit of
mass, with `C` depending only on `A`. -/
theorem ground_cloud_kinetic_energy_le (d : CalibratedData W) :
    ∃ C : ℝ → ℝ, (∀ A, 0 ≤ C A) ∧
      ∀ {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β),
      (1/2:ℝ) * (∑ j : Fin 3, w.occupiedBound j) ≤ C w.D.A * w.D.K^2 / w.D.r^2 := by
  obtain ⟨C, estimate⟩ := calibrated_bump_kinetic (Λ := Λ) d
  refine ⟨fun A => max (C A) 0, fun _ => le_max_right _ _, ?_⟩
  intro M β w
  have priced : (1/2:ℝ) * (∑ j : Fin 3, w.occupiedBound j) * w.D.p ≤
      C w.D.A * w.D.K^2 / w.D.r^2 * w.D.p := estimate w
  exact ((le_of_mul_le_mul_right priced w.p_pos)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (sq_nonneg _))

end ThermalCrystals.Ground
