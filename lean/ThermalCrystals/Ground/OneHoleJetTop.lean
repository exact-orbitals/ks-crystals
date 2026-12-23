module

public import ThermalCrystals.Ground.SobolevTraceEmbedding
public import ThermalCrystals.Ground.OneHoleShiftedExteriorForm
public import ThermalCrystals.Ground.TwoHoleShellRatesBaseRate

/-! # Jet norms and the realization of the one-tag form

The level `w` of a jet is bounded by the full norm through any order at least `|w|`. The carrier
of a realization of the one-tag form is separable, its evaluation is injective, and its norm is
`‖u‖² = holeForm (ev u) + shift ‖ev u‖²`. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

namespace OneHoleJetTop

section Generic

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H]

/-- The level `w` has squared `L²` norm at most the full norm through any order `p ≥ |w|`. -/
theorem integral_level_le_normSq (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H)
    {p : ℕ} (w : List (Fin n)) (hw : w.length ≤ p) :
    (∫ X, ‖J w X‖ ^ 2) ≤ hilbertJetNormSq J p := by
  have h := ShellRates.hardyJetIntegral_append_le J w [] 0
  rw [List.append_nil, zero_add] at h
  exact h.trans (hardyJetIntegral_le_hilbertJetNormSq J hw)

end Generic

/-- On the one-hole form domain the realization norm is the hole form plus the shift. -/
theorem norm_sq_eq_holeForm {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (receiver : Cell) (width shift : ℝ)
    (Q : E.OneHoleShiftedExteriorForm g receiver width shift) (u : Q.Carrier) :
    ‖u‖ ^ 2 = Transport.holeForm E receiver (Q.evaluation u) +
      shift * ‖Q.evaluation u‖ ^ 2 := by
  have hv : OneHoleFormDomain receiver width (Q.evaluation u) := by
    have h : Q.evaluation u ∈ Set.range Q.evaluation := Set.mem_range_self u
    rw [Q.range_eq] at h
    exact h
  have h1 : ‖u‖ ^ 2 = (inner ℂ u u).re := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  rw [h1, Q.represents, E.re_oneHoleShiftedFormPair g receiver width _ 0 hv,
    E.oneHoleRegularForm_zero_eq_holeForm g receiver width hv]
  ring

end OneHoleJetTop

end ThermalCrystals.Ground
