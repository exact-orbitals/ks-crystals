import ThermalCrystals.Ground.OneHoleJetTailWeightReps
import ThermalCrystals.Ground.OneHoleStatements

/-! # The weighted first lift of the one-hole chart column (L1)

`oneHole_weighted_first_lift_statement` is the one-hole counterpart of
`twoHole_firstLiftLevel_statement`. For an angular degree `d` and spectator weight
`𝔐^p 𝔖^q`, the weighted, smooth-masked, cusp-gauged lifted profile
`𝔐^p 𝔖^q · b_δ(U_{E,d,a})` on `PartialWaveSpace d = ℝ^{2d+3}` agrees near the origin with
the base of an `H^{d+2}` jet, with a bound uniform in the supercell, the ground mixture and
the angular component.

The order `d + 2` is the least order with `2d + 3 < 2(d + 2)`, so `jet_embedding` gives a
uniform essential bound on the weighted lifted profile near the origin. This is what the
coupling term of the residual increment (`oneHole_uniform_residual_increment_statement`)
consumes at the degrees `d < k`.

The observation data are inputs. They are the data of the chart weighted mass statement
`oneHole_chart_weighted_mass_statement`: an observation radius and a smear that fit inside
the mask's hole, with the weighted chart moments `oneHoleChartMoments` up to a field power
`A`. The power `A` is chosen from `d`, `p` and `q` before the data, so a consumer can take
the data from the chart weighted mass statement at that power and use the same weight in
the residual bound and the conormal tower.
-/

noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GateKinetic

/-- The weighted chart moments of the chart weighted mass statement for given observation
data: for field powers `a ≤ A`, all count powers `b` and all chart radii `R`, the masked
chart column has uniformly bounded `𝔐^{2a} 𝔖^{2b}` moments over the chart ball. -/
def oneHoleChartMoments {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ r_obs : ℝ)
    (η : NeutralSmear) (A : ℕ) : Prop :=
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

/-- **Weighted first lift (L1).** For each degree `d` and weight powers `p, q` there is a
field power `A` such that, for every observation radius and smear inside the mask's hole
and inside four centre radii, with weighted chart moments through `A`, the weighted masked lifted profile
`𝔐^p 𝔖^q · b_δ(U_{E,d,a})` agrees on a ball with the base of an `H^{d+2}` jet on
`PartialWaveSpace d`. The radius, the jet bound and `L₀` are uniform in the supercell, the
ground mixture and the angular component. -/
def oneHole_weighted_first_lift_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (d p q : ℕ), ∃ A : ℕ,
      ∀ (r_obs ρ : ℝ) (η : NeutralSmear) (hη : GreenSmear ρ η.profile),
        0 < r_obs → ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ → r_obs + 2 * ρ ≤ 4 * ρ_c →
        oneHoleChartMoments M c δ r_obs η A →
        ∃ (r_lift C : ℝ) (L₀ : ℕ), 0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * d + 1)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
            let W := E.oneHoleWeightRep η hη c r_obs (p : ℝ) (q : ℝ)
            ∃ J : List (Fin (2 * d + 3)) → PartialWaveSpace d → ColumnSpace S n,
              IsHilbertSobolevJet (d + 2) J ∧ hilbertJetNormSq J (d + 2) ≤ C ∧
              ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 r_lift →
                J [] X = columnMult S W (b (oneHoleLiftedProfile E c Z d a X))

end ThermalCrystals.Ground
