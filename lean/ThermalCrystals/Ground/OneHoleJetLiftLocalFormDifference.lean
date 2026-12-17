import ThermalCrystals.Ground.OneHoleJetLiftPower
import ThermalCrystals.Ground.OneHoleJetLiftSignedSource

/-! # The signed first difference on the full physical column

Keep the angular variables until after the physical Hessian estimate.
The increment is small in the shifted form on the original half gate.
Its first difference pairs the old carrier with the new difference,
so no field weight is spent on an absolute value of the force.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
attribute [local instance] InnerProductSpace.complexToReal
open private signed_real_pair from ThermalCrystals.Ground.OneHoleJetLiftSignedSource
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode

section Difference
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

end Difference

private theorem form_lipschitz {a D : ℝ} {p : Phys → ℂ}
    (jet : ∀ x : Phys, ‖x‖ ≤ a → ContDiffAt ℝ ∞ p x ∧ ‖iteratedFDeriv ℝ 1 p x‖ ≤ D)
    {x y : Phys} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    ‖p y - p x‖ ≤ D * ‖y-x‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := p) (C := D)
    (s := closedBall (0 : Phys) a)
    (fun z hz => (jet z (mem_closedBall_zero_iff.mp hz)).1.differentiableAt (by simp))
    (fun z hz => by
      rw [← norm_iteratedFDeriv_one]
      exact (jet z (mem_closedBall_zero_iff.mp hz)).2)
    (convex_closedBall 0 a) (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)

end ThermalCrystals.Ground
