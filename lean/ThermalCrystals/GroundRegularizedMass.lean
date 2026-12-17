import ThermalCrystals.GridSelectedGround
import ThermalCrystals.GridOrbitalBounds

/-! Regularization of the single canonical Γ orbital before inverse-power testing. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

theorem canonicalGround_memLp_top {L : Lattice} {β M : ℝ} {v ρ u : Cell → ℝ}
    {G i₀ : ℕ} (R : GridFDRep L β 0 v ρ G) (hG : 0 < G)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hu : IsCanonicalGridGround R i₀ u) :
    MemLp u ∞ μcell := by
  let j₀ : Fin 3 → Fin G := fun _ => ⟨0,hG⟩
  have hj₀ : gridPoint G j₀ = 0 := by ext k; simp [gridPoint,j₀]
  have hb := Quotient.grid_orbital_memLp_top R hG hM j₀ i₀
  rw [hj₀] at hb
  rw [show u = fun x => ‖(R.E 0).φ i₀ x‖ from funext hu.1]
  exact hb.norm

end ThermalCrystals.GridMinimizer
