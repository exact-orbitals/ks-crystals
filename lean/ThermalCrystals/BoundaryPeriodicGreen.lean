import ThermalCrystals.BoundaryL2Forms
import ThermalCrystals.EuclideanWeyl
import ThermalCrystals.ThermalGreenLocalInput

noncomputable section
open MeasureTheory
namespace ThermalCrystals

/-- The physical Weyl and Newton identities supply both clauses of the local
regularity input for the periodic Green representative. -/
theorem green_euclidean_regularity : GreenEuclideanRegularity :=
  euclidean_green_regularity euclidean_harmonic_weyl euclidean_newton_poisson

namespace PhysicalBoundary

/-- The full conducting-Ewald potential of every neutral motif has a weak
cubic tail and fails strong cubic integrability for each admissible Green
representative. -/
theorem nuclear_weak_not_strong_cubic {Λ : Lattice} (M : NeutralMotif Λ)
    {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    WeakCellL3 Λ (nuclear Λ M G) ∧ ¬ MemLp (nuclear Λ M G) 3 μcell := by
  classical
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  obtain ⟨H, hH, h₂, _⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular green_euclidean_regularity hG
  obtain ⟨h⟩ := green_local_regular green_euclidean_regularity hH
  have eq := h.unique g hH hG
  have hh : MemLp h.value 2 μcell := h₂.ae_eq h.ae_eq.symm
  have hc : MemLp (fun _ : Cell => g.value 0) 2 μcell := memLp_const _
  have hp := MemLp.piecewise (measurableSet_singleton (0 : Cell)).nullMeasurableSet
    (hc.restrict _) (hh.restrict _)
  have ep : ({0} : Set Cell).piecewise (fun _ => g.value 0) h.value = g.value := by
    funext x
    by_cases hx : x = 0
    · subst x
      simp
    · simpa [Set.piecewise, hx] using (eq (show x ∈ ({0}ᶜ : Set Cell) by simpa using hx))
  rw [ep] at hp
  exact primitive_motif_nuclear_bounds M green_euclidean_regularity G hG (hp.ae_eq g.ae_eq)

/-- The same-witness warm endpoint requires only the physical Gibbs–Ward
passage and the residual-producing Bloch inverse. -/
theorem crystal_boundary_with_residual_of_ward_inverse
    (physics : ∀ Λ M β, 0 < β → GibbsWardPassage Λ M β)
    (inverse : ∀ Λ β, 0 < β → H2ResidualInverse Λ β) : CrystalBoundaryWithResidual :=
  crystal_boundary_with_residual_of_l2_forms green_euclidean_regularity physics inverse

end PhysicalBoundary
end ThermalCrystals
