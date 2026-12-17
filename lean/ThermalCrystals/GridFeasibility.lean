import ThermalCrystals.GridAttainment
import ThermalCrystals.GridTargetEnergy
import ThermalCrystals.Laplacian

/-! # Faithful feasibility and constrained attainment at prescribed physical density -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- The probability-cell profile is L.vol times the physical target. One faithful capped
spectral sandwich works in every reduced fibre, so the construction is independent of G. -/
theorem grid_feasibility {L : Lattice} {G : ℕ} (hG : 0 < G) (ρ g : Cell → ℝ)
    (hlap : IsLaplacian L ρ g) {m M : ℝ} (hm : 0 < m)
    (hρ : ∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M) :
    ∃ γ : GridStates L G, HasGridDensity hG γ ρ ∧
      (∀ j i, 0 < (γ j).matrix.n i ∧ (γ j).matrix.n i < 1) ∧
      (∀ j, Function.Injective (γ j).matrix.operator) := by
  have hv := vol_pos L
  obtain ⟨η, hηρ, hηT, hηn, hηinj, _⟩ := profile_density_witness L
    (fun θ => L.vol * ρ θ) (fun θ => L.vol * g θ) (isLaplacian_smul L.vol hlap)
    (mul_pos hv hm) (fun θ => ⟨mul_le_mul_of_nonneg_left (hρ θ).1 hv.le,
      mul_le_mul_of_nonneg_left (hρ θ).2 hv.le⟩)
  let γ : GridStates L G := fun j => ⟨η, hηT _ (gridPoint_mem_BZ hG j)⟩
  refine ⟨γ, ?_, fun _ => hηn, fun _ => hηinj⟩
  filter_upwards [hηρ] with θ hθ
  change L.vol * ρ θ = gridWeight G hG * ∑ _j : Fin 3 → Fin G, η.density θ
  rw [hθ]
  symm
  calc
    _ = (∑ _j : Fin 3 → Fin G, gridWeight G hG) * (L.vol * ρ θ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [sum_gridWeight, one_mul]

/-- Part of node R1.2, for actual finite-grid states: positive bounded targets with integrable
Laplacian admit a constrained free-energy minimizer. Smoothness is not needed once
these quantitative target hypotheses hold. The supporting functional is a later step. -/
theorem constrained_grid_minimizer {L : Lattice} {G : ℕ} (hG : 0 < G)
    (β : ℝ) (hβ : 0 < β) (ρ g : Cell → ℝ) (hlap : IsLaplacian L ρ g)
    {m M : ℝ} (hm : 0 < m) (hρ : ∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M) :
    ∃ γ : GridStates L G, HasGridDensity hG γ ρ ∧
      ∀ η : GridStates L G, HasGridDensity hG η ρ →
        gridObjective hG β hβ γ ≤ gridObjective hG β hβ η := by
  obtain ⟨γ, hd, _, _⟩ := grid_feasibility hG ρ g hlap hm hρ
  exact attainment_of_grid_feasibility hG β hβ hlap.1 ⟨γ, hd⟩

end ThermalCrystals.GridMinimizer
