import ThermalCrystals.Ground.PhysicalSecondTagSourceTests

/-! # A common test for the ordered pair

The test and its ordered derivative determine both probes. The cutoff
is inside both derivatives, including when the two indices coincide.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

/-- The final cutoff contains the support of the twice differentiated test. -/
theorem pairTestSupport (η : Cutoff 3) (j k : Fin 3) (ψ : Phys → ℝ) :
    tsupport (yTestDerivative k (yTestDerivative j (⇑η * ψ))) ⊆ tsupport (⇑η) :=
  (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans
    ((tsupport_fderiv_apply_subset ℝ (yAxis j)).trans
      (tsupport_mul_subset_left (f := ⇑η) (g := ψ)))

structure PairTest (η : Cutoff 3) (j k : Fin 3) where
  ψ : Phys → ℝ
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ

variable {η : Cutoff 3} {j k : Fin 3} (p : PairTest η j k)

abbrev PairTest.τ : Phys → ℝ := yTestDerivative k (yTestDerivative j (⇑η * p.ψ))

theorem PairTest.smooth₂ : ContDiff ℝ ∞ p.τ :=
  yTestDerivative_smooth k (yTestDerivative_smooth j (η.contDiff.mul p.smooth))

theorem PairTest.compact₂ : HasCompactSupport p.τ :=
  ((show HasCompactSupport (⇑η * p.ψ) from p.compact.mul_left).fderiv_apply ℝ
    (yAxis j)).fderiv_apply ℝ (yAxis k)

theorem PairTest.support : tsupport p.τ ⊆ tsupport (⇑η) := pairTestSupport η j k p.ψ

theorem PairTest.mem : MemLp p.ψ 2 volume :=
  p.smooth.continuous.memLp_of_hasCompactSupport p.compact

theorem PairTest.mem₂ : MemLp p.τ 2 volume :=
  p.smooth₂.continuous.memLp_of_hasCompactSupport p.compact₂

end ThermalCrystals.Ground.ColdGain
