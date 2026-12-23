module

public import ThermalCrystals.Ground.OneTagRow
public import ThermalCrystals.Ground.NormingPatchAmplitude
public import ThermalCrystals.Ground.TwoHoleFieldMark
public import ThermalCrystals.Ground.TwoHoleCountMajorant
public import ThermalCrystals.Ground.TwoHoleEwaldShift

/-! Weighted mass of the masked one-hole chart column against powers of the spectator field
amplitude and smooth occupation count. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

open Interacting Transport SpectatorSymbol

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The one-hole field amplitude `𝔐` as a function of the spectator cell positions. -/
def oneHoleFieldFn (E : GroundCell M l hl) (η : NeutralSmear) (c : Phys) (r_obs : ℝ)
    (y : Fin (spectators M l) → Cell) : ℝ :=
  patchAmplitude (Λ.supercell l hl) E.cell.green η
    (twoHoleRestoredIonic M l hl E.cell.green η c
      (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)))
    (twoHoleRestoredIonic M l hl E.cell.green η c
      (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)))
    (closedBall c r_obs) ∅ y

end GroundCell

/-- The smooth one-hole count majorant at the observation centre. -/
def oneHoleCountFn {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (c : Phys)
    (y : Fin (spectators M l) → Cell) : ℝ :=
  twoHoleCountMajorant l (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) c) y

/-- The weighted moments of the masked one-tag column on a ball: for all powers `a` of the field and
`b` of the count and every radius `R`, the integral of `𝔐^(2a) 𝔖^(2b)` against the column on the
ball of radius `R` is bounded uniformly in the supercell and the ground ensemble. -/
def oneHoleChartMoments {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ r_obs : ℝ)
    (η : NeutralSmear) : Prop :=
  ∀ (a b : ℕ) (R : ℝ), ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
      let S := Λ.supercell l hl
      let n := spectators M l
      let b_mask := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
      (∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
        ENNReal.ofReal (E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2 * a) *
          oneHoleCountFn M l hl c (fun i => (p.2.2 i).1) ^ (2 * b)) *
        ENNReal.ofReal (‖b_mask (E.chartColumn c x) p‖ ^ 2) ∂(columnMeasure S n)) ≤
        ENNReal.ofReal C

end ThermalCrystals.Ground
