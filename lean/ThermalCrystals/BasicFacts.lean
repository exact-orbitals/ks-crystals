module

public import ThermalCrystals.Defs

/-!
# Elementary facts about the definitions

The zero function, the Fermi–Dirac occupations and the Haar measure on the cell. -/

open MeasureTheory
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace ThermalCrystals

theorem coeff_zero (n : Fin 3 → ℤ) : coeff (fun _ => 0) n = 0 := by simp [coeff]

theorem memH1_zero : MemH1 fun _ => (0 : ℂ) := by
  refine ⟨MemLp.zero' , ?_⟩
  simp only [coeff_zero, norm_zero]
  simp

/-- Fermi–Dirac occupations lie strictly between `0` and the Pauli cap `2`. -/
theorem fd_pos (β μ ε : ℝ) : 0 < fd β μ ε := by
  unfold fd; positivity

theorem fd_lt_two (β μ ε : ℝ) : fd β μ ε < 2 := by
  unfold fd
  have h : 1 < 1 + Real.exp (β * (ε - μ)) := by linarith [Real.exp_pos (β * (ε - μ))]
  rw [div_lt_iff₀ (by linarith)]
  linarith

end ThermalCrystals
