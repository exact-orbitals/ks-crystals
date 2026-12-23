module

public import ThermalCrystals.Ground.RetainedFirstTagConvergence
public import ThermalCrystals.Ground.LimitEquationOfSource
public import ThermalCrystals.Ground.RetainedLimitConsequences

/-! # A chart with retained contact does not exist

The lower modes of a two-tag chart with retained contact solve the limit equations, and for the
component that sees the contact the leading term contains the force between the two held electrons
(`RetainedChart.coupling`). The equations have no solution of
this kind (`RetainedChart.not_limitEquations`), so there is no such chart.
-/

@[expose] public noncomputable section
namespace ThermalCrystals.Ground.RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}

/-- The lower modes of a chart with retained contact solve the limit equations. -/
theorem RetainedChart.limitEquations (P : U.RetainedChart) : P.LimitEquations :=
  ⟨fun _ hd a τ => ⟨_, P.limitEquation_of_firstTag hd a τ (P.firstTagLimit hd a τ fun _ _ => rfl)⟩,
    P.limitEquation_of_firstTag le_rfl P.component ([], false)
      (P.firstTagLimit le_rfl P.component ([], false)
        fun _ hy => (P.firstTagLeading_component hy).symm)⟩

/-- **A sequence with retained contact has no two-tag chart.** -/
theorem retainedChart_absurd :
  ∀ {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (U : RetainedSequence M c),
      U.RetainedChart → False :=
  fun _ P => P.not_limitEquations P.limitEquations

end ThermalCrystals.Ground.RetainedSequence
