module

public import ThermalCrystals.StateMixture
public import ThermalCrystals.WeightedDerivatives

/-! # The tagged Hessian of an eigenstate -/

@[expose] public noncomputable section
namespace ThermalCrystals.Interacting
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The contribution of the eigenstate `Ψ_t` to the tagged Hessian per primitive cell: the weight
times `∑_i ∑_j ‖∂²_{ij} Ψ_t‖²`, divided by the number of primitive cells. -/
def StateMixture.tagHessianCost (B : StateMixture M β l hl) (t : ℕ) : ℝ :=
  ((l:ℝ)^3)⁻¹ * B.weight t *
    ∑ i : Fin (M.q*l^3), ∑ j : Fin 3, ‖WeightedDerivatives.second (L.supercell l hl) (B.ψ t) i j‖^2

theorem StateMixture.tagHessianCost_nonneg (B : StateMixture M β l hl) (t : ℕ) :
    0 ≤ B.tagHessianCost t :=
  mul_nonneg (mul_nonneg (by positivity) (B.weight_nonneg t))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end ThermalCrystals.Interacting
