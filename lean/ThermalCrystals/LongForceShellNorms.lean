module

public import ThermalCrystals.Defs

/-! The density in space of a vector that depends on the configuration of the electrons: its
conditional expectation given the position of the tagged electron, times the density of the tag. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace ThermalCrystals

variable {X V : Type*} [MeasurableSpace X]

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The conditional expectation of the force given the position of the tag, times the density of
the tag. -/
def longForceDensity (η : Measure (X × Y)) [IsFiniteMeasure η]
    (ρ : X → ℝ≥0) (mark : Y → V)
    (_hm : Integrable (fun z : X × Y => mark z.2) η) (x : X) : V :=
  (ρ x : ℝ) • (∫ y, mark y ∂η.condKernel x)

omit [CompleteSpace V] in
/-- The integral of the force density over a set `s` is the expectation of the force over the
event that the tag lies in `s`. -/
theorem longForceDensity_pairing {η : Measure (X × Y)} [IsFiniteMeasure η] {ν : Measure X}
    {ρ : X → ℝ≥0} {mark : Y → V} (hρ : Measurable ρ)
    (hmarg : η.fst = ν.withDensity fun x => (ρ x : ℝ≥0∞))
    (hm : Integrable (fun z : X × Y => mark z.2) η) {s : Set X} (hs : MeasurableSet s) :
    (∫ x in s, longForceDensity η ρ mark hm x ∂ν) =
      (∫ z in s ×ˢ Set.univ, mark z.2 ∂η) := by
  have h := η.setIntegral_condKernel_univ_right hs hm.integrableOn
  rw [hmarg] at h
  rw [setIntegral_withDensity_eq_setIntegral_smul hρ
    (fun x => ∫ y, mark y ∂η.condKernel x) hs] at h
  exact h

end ThermalCrystals
