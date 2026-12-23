module

public import ThermalCrystals.Ground.LiftGraphTransport

/-! # The value and the gradient of an element of the graph

The form coordinate determines the value. Weak uniqueness then identifies
all the gradient coordinates without inspecting the graph's internal scaling.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace F] in
/-- Evaluation factors through the transverse projection. -/
theorem energyValue_apply (I : F →L[ℝ] H) (z : energyGraph n I) :
    energyValue I z = I.compLpL 2 volume (energyTransverse I z) := rfl

omit [CompleteSpace F] in
/-- Keep the specified form preimage and recover the specified weak rows. -/
theorem energyGraph_of_rows (I : F →L[ℝ] H) (q : Column n F) (u : Column n H)
    (g : Fin n → Column n H) (eq : I.compLpL 2 volume q = u)
    (weak : HasHilbertWeakGradientN u (fun i => g i)) :
    ∃ z : energyGraph n I, energyTransverse I z = q ∧ energyValue I z = u ∧
      ∀ i, energyGradient I i z = g i := by
  let z := energyOf I q g (eq.symm ▸ weak)
  have form : energyTransverse I z = q := rfl
  have value : energyValue I z = u := (energyValue_apply I z).trans
    ((congrArg (I.compLpL 2 (volume : Measure (Euclid n))) form).trans eq)
  exact ⟨z, form, value, GraphTransport.gradient_eq
    (df := fun i => energyGradient I i z) (dg := g) (energyValue_gradient I z) weak value⟩

end ThermalCrystals.Ground.LiftRegularity
