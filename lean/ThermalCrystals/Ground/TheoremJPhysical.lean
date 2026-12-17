import ThermalCrystals.Ground.TheoremJPhysicalStatements
import ThermalCrystals.Ground.TheoremJLimit

/-!
# Theorem J, physical layer: the norming vector

`GroundCell.inner_twoHoleNormingVector`: `⟨Ξ, w_i⟩ = Σ_j (H_L)_{ij} ⟨Ξ, p_j(0)⟩`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary

/-- `⟨Ξ, w_i⟩ = Σ_j (H_L)_{ij} ⟨Ξ, p_j(0)⟩`. -/
theorem GroundCell.inner_twoHoleNormingVector {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (Z ζ δ : ℝ)
    (k : ℕ) (b : Fin (2*k+1)) (i : Fin 3)
    (Ξ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :
    inner ℂ Ξ (E.twoHoleNormingVector hN g c R Z ζ δ k b i) =
      ∑ j : Fin 3, ((E.twoHolePairHessian g c R i j : ℝ) : ℂ) *
        inner ℂ Ξ (E.twoHoleLeadingTrace hN c R Z ζ δ k b j) := by
  unfold GroundCell.twoHoleNormingVector
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]

end ThermalCrystals.Ground
