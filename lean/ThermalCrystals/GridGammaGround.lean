import ThermalCrystals.ContinuumTargetGround
import ThermalCrystals.GammaDiamagnetic
import ThermalCrystals.GammaVariational
import ThermalCrystals.GridOrbitalBounds

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.GammaGround
open ThermalCrystals.Quotient ThermalCrystals.Uniqueness

/-- The modulus of a minimizing Γ orbital is a real nonnegative normalized weak
ground state. The comparison uses the unaltered canonical grid bases. The trial
upper bound holds for their lowest eigenvalues; every level obeys the lower bound. -/
theorem grid_ground_comparisons {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β μ v ρ G) (hβ : 0 < β) (hG : 0 < G) (hρ : Integrable ρ μcell)
    (hv : AEStronglyMeasurable v μcell) {C : ℝ}
    (hC : ∀ κ ∈ BZ, ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re) :
    ∃ (i₀ : ℕ) (ij : (Fin 3 → Fin G) → ℕ) (g : Cell → ℝ),
      (∀ x, g x = ‖(R.E 0).φ i₀ x‖) ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, (g x)^2 ∂μcell) = 1 ∧ IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((R.E 0).ε i₀) ∧
      (∀ n, (R.E 0).ε i₀ ≤ (R.E 0).ε n) ∧
      (∀ j n, (R.E (gridPoint G j)).ε (ij j) ≤ (R.E (gridPoint G j)).ε n) ∧
      (∀ j n, (R.E 0).ε i₀ ≤ (R.E (gridPoint G j)).ε n) ∧
      ∀ j, (R.E (gridPoint G j)).ε (ij j) ≤ (R.E 0).ε i₀ + L.kin (gridPoint G j) 0 := by
  let j₀ : Fin 3 → Fin G := fun _ => ⟨0,hG⟩
  have hj₀ : gridPoint G j₀ = 0 := by ext i; simp [gridPoint,j₀]
  have hfd := Passage.grid_fd_summable R hρ hG
  exact ground_comparisons R.E (gridPoint G) (gridPoint_mem_BZ hG) hβ (hj₀ ▸ hfd j₀) hfd hv hC

end ThermalCrystals.GammaGround
