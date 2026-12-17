import ThermalCrystals.Ground.TheoremJPhysicalStatements
import ThermalCrystals.Ground.TheoremJProducerStatements
import ThermalCrystals.Ground.TwoHoleMultiplierIMS

/-!
# Theorem J (I-R′): external inputs of the row limits

This file names inputs of the row limits (I-R′). Each is a named `Prop`; its intended producer
is in its docstring.

* `GroundCell.twoHoleTestedBSource`: the tested first-tag source `⟨Θ, r^{−d}[B F]_d^a(r, y)⟩`, the
  ungauged analogue of `twoHoleLiftedSource`.
* (C6-mult) `theoremJ_tagMultiplier_statement`: the one-tag spectator increments are smooth in the
* (C6-mult) `theoremJ_tagMultiplier_statement`: the one-tag spectator increments are smooth in the
  tag displacement on a fixed ball, with all derivatives up to a given order bounded on the
  admissible region (sharp symbol at `16δ/l` equal to one, count and field symbols at most `K₁`),
  and each Taylor coefficient at the centre is, on that region, a bounded multiple of a symmetric
  gate with `|g| ≤ 1` and bounded spectator gradient (the input of Lemma Q,
  `TheoremJAdmissible.mult`).
* (C6-pair) `theoremJ_pairDeriv_bounded_statement`: for every order `j ≥ 1`, the `j`-th derivative
  of the lifted supercell Green function on the extended fundamental chart is at most
  `C/‖w‖^{j+1}`, uniformly in the volume (generalizes (C6) `theoremJ_pairHessian_bounded_statement`,
  the case `j = 2`).

The other inputs of (I-R′) are already named: the receiver `twoHole_receiver_statement`
(the lifted-mode jet bound with the `H_y³` level of (C2), the tested equation (28) and the sphere
bound (C3)), (C4) `lower`,
the second-trace identification `theoremJ_secondTrace_identification_statement` with its two
supporting lemmas, and the norming
test (`PhysicalNormingTest.graph` gives Lemma FP together with the form jets of the lifted-mode jet bound, so FP needs no
separate statement).
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport GateKinetic

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **Tested first-tag source** `⟨Θ, r^{−d}[B F]_d^a(r, y)⟩` on the degree-`d` chart, with the
first-tag increment `B(x, y)` cut off to the two-hole exterior at physical scale `δ_ext`. -/
def twoHoleTestedBSource (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ_ext : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (z : Chart d) : ℂ :=
  inner ℂ Θ ((‖z.1‖⁻¹ ^ d) •
    angCoeff ⟨d, a⟩
      (fun x => E.twoHoleBMultiplier hN g c R δ_ext x z.2 (E.twoHoleChartColumn hN c R (x, z.2)))
      ‖z.1‖)

end GroundCell

/-- **(C6-mult) Tag multipliers**. Fix the Taylor orders `j_c` (first tag, at `c`) and `j_R` (second tag, at `R`). On
the admissible region (the sharp two-hole symbol at `16δ/l` is one, the count and field symbols
are at most `K₁`), for `l ≥ L₀`:
* the one-tag increment `x ↦ u_c(x; q)` is `C^{j_c + 1}` on `ball 0 r_m` with
  `‖D^j u_c(x; q)‖ ≤ C` for `j ≤ j_c + 1`; likewise `y ↦ u_R(y; q)` up to order `j_R + 1`;
* every Taylor coefficient `D^j u_c(0; q)[e_ι]`, `1 ≤ j ≤ j_c`, and `D u_R(0; q)[e_b]` is, on
  the admissible region, `C` times a symmetric gate `γ` with `|γ| ≤ 1` and
  `Σ |∇γ|² ≤ C` everywhere.

Producer: the field-symbol majorant of the spectator Coulomb sums (on the admissible region the
sharp symbol `twoHoleSymbol X Y (16δ/l)` keeps every spectator at distance `≥ 32δ` from both
centres, and the derivatives of `1/|x − q_i|` are summed against the patch amplitude `M`), and the
smooth gate construction of the norming package (`normingFieldGate`), cut off by the hole mask
`twoHoleSmoothMask X Y (8δ/l)`. -/
def theoremJ_tagMultiplier_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ),
    TwoHoleCentreData M c p_R r₀ s₀ →
    ∀ (j_c j_R : ℕ),
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ r_m : ℝ, 0 < r_m ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
        ∀ (r_obs : ℝ), 0 < r_obs → r_obs ≤ R₀ → ∀ (K₁ : ℝ),
        ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
            (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
            let S := Λ.supercell l hl
            let n := M.q * l ^ 3 - 2
            let X := cellPoint S c
            let Y := cellPoint S R
            let good : ColumnIndex' n → Prop := fun p =>
              twoHoleSymbol X Y (16 * δ / (l : ℝ)) n p = 1 ∧
                E.twoHoleCountSymbol c R p ≤ K₁ ∧
                E.twoHoleFieldSymbol η c R Z ζ r_obs p ≤ K₁
            let u_c : SectorConfig n → Phys → ℝ := fun q x =>
              twoHoleOneTagIncrement M l hl g X x q
            let u_R : SectorConfig n → Phys → ℝ := fun q y =>
              twoHoleOneTagIncrement M l hl g Y y q
            -- derivative bounds on the tag balls
            (∀ p : ColumnIndex' n, good p →
              ContDiffOn ℝ (j_c + 1) (u_c p.2.2.2) (ball 0 r_m) ∧
              ContDiffOn ℝ (j_R + 1) (u_R p.2.2.2) (ball 0 r_m) ∧
              (∀ j, j ≤ j_c + 1 → ∀ x ∈ ball (0 : Phys) r_m,
                ‖iteratedFDeriv ℝ j (u_c p.2.2.2) x‖ ≤ C) ∧
              (∀ j, j ≤ j_R + 1 → ∀ y ∈ ball (0 : Phys) r_m,
                ‖iteratedFDeriv ℝ j (u_R p.2.2.2) y‖ ≤ C)) ∧
            -- Taylor coefficients at the centres are bounded multiples of Lemma Q gates
            (∀ j, 1 ≤ j → j ≤ j_c → ∀ ι : Fin j → Fin 3,
              ∃ (γ : Rep n) (G : FirstDerivatives S γ),
                (∀ q, |γ q| ≤ 1) ∧
                (∀ (π : Equiv.Perm (Fin n)) q, γ (q ∘ π) = γ q) ∧
                (∀ q, ∑ i, ∑ b, (G.d i b q) ^ 2 ≤ C) ∧
                ∀ p : ColumnIndex' n, good p →
                  iteratedFDeriv ℝ j (u_c p.2.2.2) 0 (fun t => EuclideanSpace.single (ι t) 1) =
                    C * γ p.2.2.2) ∧
            (∀ b : Fin 3,
              ∃ (γ : Rep n) (G : FirstDerivatives S γ),
                (∀ q, |γ q| ≤ 1) ∧
                (∀ (π : Equiv.Perm (Fin n)) q, γ (q ∘ π) = γ q) ∧
                (∀ q, ∑ i, ∑ b', (G.d i b' q) ^ 2 ≤ C) ∧
                ∀ p : ColumnIndex' n, good p →
                  fderiv ℝ (u_R p.2.2.2) 0 (EuclideanSpace.single b 1) = C * γ p.2.2.2)

/-- **(C6-pair) Derivatives of the supercell Green function** (generalizes (C6),
`theoremJ_pairHessian_bounded_statement`). For every order `j`, uniformly in the volume, the
`j`-th derivative of the lifted periodic Green function at a nonzero point of the extended
fundamental chart is at most `C/‖w‖^{j+1}`, for every order `j ≥ 1`.

Producer: `supercell_green_partial_physCartesianDeriv_bound`, the same producer as (C6). -/
def theoremJ_pairDeriv_bounded_statement : Prop :=
  ∀ (Λ : Lattice) (j : ℕ), 1 ≤ j → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (w : Phys), w ≠ 0 →
        (∀ i : Fin 3, |toCoord (Λ.supercell l hl) w i| ≤ 3 / 4) →
          ContDiffAt ℝ j ((Λ.supercell l hl).lift g.value) w ∧
          ‖iteratedFDeriv ℝ j ((Λ.supercell l hl).lift g.value) w‖ ≤ C / ‖w‖ ^ (j + 1)

end ThermalCrystals.Ground
