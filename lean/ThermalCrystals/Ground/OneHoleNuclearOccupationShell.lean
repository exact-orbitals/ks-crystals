import ThermalCrystals.Ground.OneHoleNuclearOccupation
import ThermalCrystals.Ground.OneHoleNuclearOriginalProbe
import ThermalCrystals.Ground.OneHoleNuclearFourierShell

/-! # Occupation on one physical count shell at the original nucleus -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic Transport

/-- The probe in the replacement inequality measures precisely the selected
column with the original nuclear cutoff, including the physical volume. -/
theorem oneHoleNuclear_shell_occupation {S : Lattice} {m n : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (y : Phys) (fit : ChartFits S (2 * r₀))
    (χ : C(Cell, ℝ)) (j : ℕ) (v : ColumnSpace S n)
    (hf : ∀ k σ, columnSlice v k σ ∈ FermionSpace S n) (i : Fin 3 → ℤ) :
    let P := oneHoleNuclear_original_profile S hr₀ y fit
    let g := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ 0 j v)
    HasSum (fun k => ∑ σ : Fin 2, ∑ s : Fin 2,
      annihilatorSquare S (cutoffPlaneWave S P.val s i)
        (physicalShell S n χ j ⟨columnSlice v k σ, hf k σ⟩).val) (S.vol * ‖g i‖^2) := by
  intro P g
  refine (oneHoleNuclear_selected_occupation hn P.val
    (oneHoleNuclear_shellColumn χ 0 j v) i).congr_fun fun k => ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [oneHoleNuclear_shellColumn_slice χ j v k σ (hf k σ)]

end ThermalCrystals.Ground
