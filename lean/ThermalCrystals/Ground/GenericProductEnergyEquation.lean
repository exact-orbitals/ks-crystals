import ThermalCrystals.Ground.GenericProductWeakEquation

/-! # Form realization of a weak equation on the chart product core -/

open Set
noncomputable section
namespace ThermalCrystals.Ground.ColumnEngine

/-- Both energy functionals have the given weak action on joint chart tests. -/
structure ProductEnergyEquation (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (formAction source : V →L⋆[ℂ] ℂ) where
  X : Type*
  [groupX : NormedAddCommGroup X]
  [spaceX : NormedSpace ℝ X]
  B : Type*
  chart : Set X
  domain : B → Prop
  atom : (X → ℂ) → B → V
  (lhs rhs : (X → ℂ) → B → ℂ)
  weak : ProductWeakEquation chart domain lhs rhs
  lhs_action : ProductWeakEquation chart domain (fun φ b => formAction (atom φ b)) lhs
  rhs_action : ProductWeakEquation chart domain rhs (fun φ b => source (atom φ b))

namespace ProductEnergyEquation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {formAction source : V →L⋆[ℂ] ℂ} (e : ProductEnergyEquation V formAction source)

attribute [local instance] groupX spaceX

/-- Closed span of the physical core in the energy topology of the realized equation. -/
def energyCore : Set V := closure (Submodule.span ℂ (productTestAtoms e.chart e.domain e.atom) : Set V)

end ProductEnergyEquation
end ThermalCrystals.Ground.ColumnEngine
