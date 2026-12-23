module

public import ThermalCrystals.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Cutoffs of a symmetric operator

The properties of the spectral projection of a symmetric operator to values above a threshold `R`,
stated as hypotheses on a bounded operator `P`. -/

open Filter Topology
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals

/-- The operator `P` maps the domain of `A` into itself, with `‖P x‖ ≤ ‖A x‖ / R` and
`‖A P x‖ ≤ ‖A x‖`. -/
structure SpectatorTailCutoff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (A : D →ₗ[ℂ] H) (P : H →L[ℂ] H) (R : ℝ) : Prop where
  maps_domain : ∀ x : D, P (x : H) ∈ D
  tail_bound : ∀ x : D, ‖P (x : H)‖ ≤ ‖A x‖ / R
  graph_bound : ∀ x : D, ‖A ⟨P (x : H), maps_domain x⟩‖ ≤ ‖A x‖

/-- The bounds of `P x` and `A P x` for a vector with `‖A x‖ ≤ C_w`. -/
theorem SpectatorTailCutoff.control {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} {A : D →ₗ[ℂ] H}
    {P : H →L[ℂ] H} {R Cw : ℝ} (hP : SpectatorTailCutoff D A P R)
    (hR : 0 < R) (x : D) (hx : ‖A x‖ ≤ Cw) :
    ‖P (x : H)‖ ≤ Cw / R ∧ ‖A ⟨P (x : H), hP.maps_domain x⟩‖ ≤ Cw := by
  exact ⟨(hP.tail_bound x).trans (div_le_div_of_nonneg_right hx hR.le),
    (hP.graph_bound x).trans hx⟩

end ThermalCrystals
