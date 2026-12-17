import ThermalCrystals.QuotientGradientResidualMesh

/-! Uniform cubic residual for p=2 and its implication for fixed mesh inverses. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Interior

/-- The actual represented potential has a common L³ residual at density exponent
two, independent of the mesh and of the L² norm of the chosen potential. -/
theorem uniform_quotient_residual_two (L : Lattice) {β m M K : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (_R : GridFDRep L β 0 v ρ G),
      0 < G → MemLp v 2 μcell → IsSmoothCell ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      MemLp (fun x => v x-lap x/(4*ρ x)) 3 μcell ∧
        eLpNorm (fun x => v x-lap x/(4*ρ x)) 3 μcell ≤ C :=
  uniform_residual_of_campanato L (canonicalCampanatoGradient L) hβ hm hM

end ThermalCrystals.Interior
