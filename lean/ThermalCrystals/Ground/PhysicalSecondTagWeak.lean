import ThermalCrystals.Ground.PhysicalSecondTagLp
import ThermalCrystals.Ground.LiftWeakMatrixDerivative

/-! # Weak product rules for the physical spectator form on the second-tag chart -/

noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)
local instance physicalWeakCarrierReal : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.complexToReal

/-- First distributional product rule on the true chart, at any order of the
physical spectator coefficient. A test may include the centre. -/
theorem PhysicalSecondTagFields.weak_derivative (ha : 0<a) (d : ℕ) (dir : Fin d → Phys)
    (u : Column 3 Q.Carrier) (du : Fin 3 → Column 3 Q.Carrier)
    (weak : HasHilbertWeakGradientN u (fun i => du i)) (φ : Phys → ℝ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (inside : tsupport φ⊆ball (0:Phys) a)
    (z : Q.Carrier) (i : Fin 3) :
    let e := EuclideanSpace.single i (1:ℝ)
    (∫ y, fderiv ℝ φ y e*inner ℝ (F.op d dir y (u y)) z) =
      -((∫ y, φ y*inner ℝ (F.op (d+1) (Fin.cons e dir) y (u y)) z)+
        (∫ y, φ y*inner ℝ (F.op d dir y (du i y)) z)) :=
  weak_matrix_derivative _ (F.op d dir) (fun j => F.op (d+1) (Fin.cons (EuclideanSpace.single j (1:ℝ)) dir))
    (F.continuous ..) (fun _ => F.continuous ..) (fun y => F.symmetric ha d dir y) (fun _ y => F.symmetric ha (d+1) _ y)
    (fun _ _ hy => F.operator_line d dir _ hy) u du weak φ hs hc inside z i

end ThermalCrystals.Ground.GroundCell
