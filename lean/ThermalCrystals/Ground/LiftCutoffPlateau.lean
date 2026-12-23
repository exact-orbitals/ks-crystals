module

public import ThermalCrystals.Ground.LiftChartCutoff

/-! # A constant plateau kills every cutoff derivative locally -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace ThermalCrystals.Ground.LiftRegularity

variable {m : ℕ}

/-- A constant value on an open set gives the same value near each point of the set. -/
theorem cutoff_eventuallyEq_of_eqOn (χ : Cutoff m) {Ω : Set (Euclid m)} (ho : IsOpen Ω)
    {c : ℝ} (flat : ∀ y ∈ Ω, χ y = c) {x : Euclid m} (hx : x ∈ Ω) :
    ⇑χ =ᶠ[𝓝 x] fun _ => c :=
  Filter.Eventually.mono (ho.mem_nhds hx) (fun y hy => flat y hy)

/-- A derivative of a locally constant cutoff vanishes throughout a neighborhood,
so the same result applies to successive derivatives. -/
theorem cutDeriv_eventuallyEq_zero (χ : Cutoff m) (i : Fin m) {x : Euclid m} {c : ℝ}
    (flat : ⇑χ =ᶠ[𝓝 x] fun _ => c) :
    ⇑(cutDeriv i χ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
  filter_upwards [flat.fderiv (𝕜 := ℝ)] with y h
  change fderiv ℝ (⇑χ) y (EuclideanSpace.single i 1) = 0
  rw [h]
  simp

/-- The cutoff contributes no derivative on an open plateau. -/
theorem cutDeriv_eq_zero_of_plateau (χ : Cutoff m) {Ω : Set (Euclid m)} (ho : IsOpen Ω)
    (flat : ∀ y ∈ Ω, χ y = 1) {x : Euclid m} (hx : x ∈ Ω) (i : Fin m) :
    cutDeriv i χ x = 0 :=
  (cutDeriv_eventuallyEq_zero χ i (cutoff_eventuallyEq_of_eqOn χ ho flat hx)).eq_of_nhds

end ThermalCrystals.Ground.LiftRegularity
