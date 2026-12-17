import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedField

/-! # Pair the lifted flux before differentiating the coefficient -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {m : ℕ} {X Q : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Read the coefficient and transfer the adjoint before choosing the inner column. -/
private theorem fieldActionPair {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : X →L[ℝ] W) (T : U →L[ℝ] (W →L[ℝ] W))
    (B : Lp U ∞ (volume : Measure Phys)) (u : Column 3 W) :
    let V := T.compLpL (σ := RingHom.id ℝ) ∞ (volume : Measure Phys) B
    ∀ᵐ y ∂volume, ∀ θ : X,
      inner ℝ ((P.adjoint.compLpL 2 volume (secondTagFormAction V u)) y) θ =
        inner ℝ (T (B y) (u y)) (P θ) := by
  intro V
  have read : ⇑V =ᵐ[volume] fun y => T (B y) := T.coeFn_compLpL (σ := RingHom.id ℝ) B
  filter_upwards [P.adjoint.coeFn_compLpL (secondTagFormAction V u),
    secondTagFormAction_ae V u, read] with y a b c
  intro θ
  change secondTagFormAction V u y = V y (u y) at b
  change V y = T (B y) at c
  rw [a, adjoint_inner_left, b, c]

/-- The matrix acts on the inner column. Its projection adjoint transfers
to the test on a common set of full measure for all tests. -/
theorem m1_step_flux_pair (P : X →L[ℝ] Column m Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (u : Column 3 (Column m Q)) :
    ∀ᵐ y ∂volume, ∀ θ : X, inner ℝ (m1StepFlux P B u y) θ =
      inner ℝ ((B y).compLpL 2 volume (u y)) (P θ) :=
  fieldActionPair (U := Q →L[ℝ] Q) (W := Column m Q) P
    ((ContinuousLinearMap.id ℝ (Q →L[ℝ] Q)).compLpL₂ 2 (volume : Measure (Space m))) B u

end ThermalCrystals.Ground.LiftRegularity
