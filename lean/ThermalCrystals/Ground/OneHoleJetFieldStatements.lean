import ThermalCrystals.Ground.OneHoleJetRowStatements
import ThermalCrystals.Ground.NormingPatchAmplitude
import ThermalCrystals.Ground.TwoHoleFieldMark
import ThermalCrystals.Ground.TwoHoleCountMajorant
import ThermalCrystals.Ground.TwoHoleEwaldShift

/-! # The weighted mass of the one-hole chart column

The weighted one-tag conormal tower pays its root word by a moment of the masked chart
column against powers of two spectator weights:
* the field amplitude `𝔐 = (1 + ∫_{B(c, r_obs)} |F|²)^{1/2}`, where `F` is the smeared
  spectator field plus the clamped ionic field with the receiver's own pole restored to its
  regular part (`twoHoleRestoredIonic` at the site charge of `c`), the tag omitted;
* the count majorant `𝔖` at the receiver (`twoHoleCountMajorant` with both holes at the
  receiver).

`oneHole_chart_weighted_mass_statement` asks for these moments uniformly in the supercell
and the ground mixture, for every field power up to a prescribed order, every count power
and every chart radius. The observation ball and the smear are chosen first, depending only
on the motif, the centre, the mask width and the maximal field power. The ball and the
smear lie inside the smooth mask's hole, so on the mask's support `F` is the harmonic
spectator field on the ball.
-/

noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport SpectatorSymbol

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

/-- The one-hole count majorant `𝔖` at the receiver. -/
def oneHoleCountFn {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (c : Phys)
    (y : Fin (spectators M l) → Cell) : ℝ :=
  twoHoleCountMajorant l (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) c) y

/-- **Weighted chart mass (requirement of the weighted one-tag tower).** For every maximal
field power `A` there are an observation radius and a smear inside the mask's hole such
that, for all field powers `a ≤ A`, count powers `b` and chart radii `R`, the masked chart
column has uniformly bounded `𝔐^{2a} 𝔖^{2b}` moments over the chart ball. -/
def oneHole_chart_weighted_mass_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ A : ℕ,
      ∃ (r_obs ρ : ℝ) (η : NeutralSmear), 0 < r_obs ∧ GreenSmear ρ η.profile ∧
        ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ ∧
        ∀ (a b : ℕ), a ≤ A → ∀ R : ℝ, ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
            let S := Λ.supercell l hl
            let n := spectators M l
            let b_mask := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
            (∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
              ENNReal.ofReal (E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2 * a) *
                oneHoleCountFn M l hl c (fun i => (p.2.2 i).1) ^ (2 * b)) *
              ENNReal.ofReal (‖b_mask (E.chartColumn c x) p‖ ^ 2) ∂(columnMeasure S n)) ≤
              ENNReal.ofReal C

end ThermalCrystals.Ground
