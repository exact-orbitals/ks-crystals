import ThermalCrystals.Ground.OneHoleStatements
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Inputs of the conditional one-hole nuclear chart proof

Statement (2) supplies the residual, mass and form estimates for the very same
masked trace used by Statement (4). Project these estimates without taking
ownership of the producer or exposing a second shared premise.
-/

noncomputable section

namespace ThermalCrystals.Ground

open MeasureTheory PhysicalBoundary

private theorem oneHoleNuclear_count_integrable {S : Lattice} {n : ℕ}
    (v : ColumnSpace S n) {U : Set Cell} (hU : MeasurableSet U) (d : ℕ) :
    Integrable (fun p : ColumnIndex n => (1 + taggedCount U p.2.2) ^ d * ‖v p‖ ^ 2)
      (columnMeasure S n) := by
  have hm : Measurable fun p : ColumnIndex n => (1 + taggedCount U p.2.2) ^ d :=
    (((measurable_taggedCount hU).comp (measurable_snd.comp measurable_snd)).const_add 1).pow_const d
  refine ((Lp.memLp v).norm.integrable_sq).bdd_mul (c := (1 + (n : ℝ)) ^ d)
    hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h₀ := LocalBudget.taggedCount_nonneg U p.2.2
  have h₁ := LocalBudget.taggedCount_le_card U p.2.2
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- The four structural conclusions of Statement (4) do not use the lifted equation. -/
theorem oneHoleNuclear_maskedTrace_structure {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z : ℝ) {δ r₀ : ℝ}
    (hδ : 0 < δ) (hr : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ) (a : Fin (2 * k + 1)) :
    let S := Λ.supercell l hl
    let z := oneHoleMaskedTrace E c Z δ k a
    Transport.ColumnSpectatorAntisymm S z ∧ Transport.ColumnSpectatorSymm S z ∧
      Transport.HasHole S c (oneHolePhysRadius Λ δ) z ∧ Transport.HasHole S c (2 * r₀) z := by
  have hh := hasHole_oneHoleMaskedTrace E c Z hδ k a
  exact ⟨columnSpectatorAntisymm_oneHoleMaskedTrace E c Z δ k a,
    columnSpectatorSymm_oneHoleMaskedTrace E c Z δ k a, hh, Transport.holeLower_hasHole_mono hh hr⟩

/-- The smooth mask vanishes on a strictly larger projected hole even at the limiting
chart radius `2 * r₀ = oneHolePhysRadius Λ δ`. -/
theorem oneHoleNuclear_maskedTrace_hole_margin {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z : ℝ) {δ r₀ : ℝ}
    (hδ : 0 < δ) (hr : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ) (a : Fin (2 * k + 1)) :
    ∃ r : ℝ, 2 * r₀ < r ∧ Transport.HasHole (Λ.supercell l hl) c r
      (oneHoleMaskedTrace E c Z δ k a) := by
  have hpos := oneHolePhysRadius_pos Λ hδ
  refine ⟨(3 / 2 : ℝ) * oneHolePhysRadius Λ δ, hr.trans_lt (by linarith), ?_⟩
  have hfit : ‖toCoordCLM Λ‖ * ((3 / 2 : ℝ) * oneHolePhysRadius Λ δ) < 2 * δ := by
    have hmul := mul_oneHolePhysRadius_le Λ hδ.le
    calc
      _ = (3 / 2 : ℝ) * (‖toCoordCLM Λ‖ * oneHolePhysRadius Λ δ) := by ring
      _ < _ := by linarith
  exact hasHole_oneHoleSmoothMask_of_fit hl (spectators M l) c hδ hfit
    (oneHoleFreeCoeff E c Z δ k a)

end ThermalCrystals.Ground
