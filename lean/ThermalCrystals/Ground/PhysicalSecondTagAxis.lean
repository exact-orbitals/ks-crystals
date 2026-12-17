import ThermalCrystals.Ground.PhysicalSecondTagLp
import ThermalCrystals.Ground.PhysicalSecondTagSourceTests

/-! # First and second physical coefficient bounds on coordinate directions -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground
open LiftRegularity

theorem LiftRegularity.yAxis_norm (i : Fin 3) : ‖yAxis i‖ = 1 := by
  simp [yAxis, EuclideanSpace.single, PiLp.norm_single]

namespace GroundCell
open PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)

theorem PhysicalSecondTagFields.lp_axis_bound (i : Fin 3) :
    ∀ᵐ y ∂volume, ‖F.lp 1 (Fin.cons (yAxis i) Fin.elim0) y‖ ≤ K 1 := by
  simpa only [Fin.prod_univ_one, Fin.cons_zero, yAxis_norm, mul_one] using
    F.lp_bound 1 (Fin.cons (yAxis i) Fin.elim0)

/-- The order is j then k, including the diagonal j = k. -/
theorem PhysicalSecondTagFields.lp_pair_axis_bound (j k : Fin 3) :
    ∀ᵐ y ∂volume, ‖F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0)) y‖ ≤ K 2 := by
  simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_zero,
    yAxis_norm, mul_one] using F.lp_bound 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))

end GroundCell
end ThermalCrystals.Ground
