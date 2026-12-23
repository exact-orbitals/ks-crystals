module

public import ThermalCrystals.CountWindowMoments

/-! # The weighted tagged Hessian

Let `θ` be a smooth cutoff of radius `a` around a point `y`, and `n_U` the number of electrons in a
ball `U` around `y`. The weighted tagged Hessian is the average over the levels of the squares of
the wave function and of its first and pure second derivatives in one electron, with the weight
`θ(xᵢ) (1 + n_U)^m`, summed over the electrons. Its uniform bound is the estimate of the tagged
Hessian that the bound of the short-range force uses. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Interacting
open RadialCountCutoff

/-- The weighted `H²` density of a function `u`: the sum over the electrons `i` of the integrals
of `|u|² + ∑_j |∂_{i,j} u|² + ∑_j |∂²_{i,j} u|²` with the weight `θ(xᵢ) (1 + n_U)^m`. -/
def weightedTagH2 (S : Lattice) {N : ℕ} (θ : Cell → ℝ) (U : Set Cell) (m : ℕ)
    (u : SpaceSpinL2 S N) : ℝ :=
  ∑ i, ∫ q, θ (q i).1 * (1 + electronCount U q)^m *
    (‖u q‖^2 + ∑ j, ‖WeightedDerivatives.first S u i j q‖^2 + ∑ j, ‖WeightedDerivatives.second S u i j q‖^2)
    ∂fermionConfigMeasure S N

/-- **The uniform bound of the weighted tagged Hessian** with the exponent `m`. For all radii `a,
R > 0` there is a constant `H` such that for all large supercells, every centre `y` and every `J`

`∑_{t<J} w_t ∑_i ∫ θ(xᵢ) (1 + n_U)^m (|ψ_t|² + |∇ᵢψ_t|² + ∑_j |∂²_{i,j}ψ_t|²) ≤ H`.

Here `θ = countProfile_cartesian S y a` is one on the ball of radius `a` around `y` and zero outside
the ball of radius `2a`, and `U = countWindow S y R` is the closed ball of radius `2R`. -/
def WeightedTaggedHessian {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, B.weight t *
        weightedTagH2 (Λ.supercell l hl) (countProfile_cartesian (Λ.supercell l hl) y ha).val
          (countWindow (Λ.supercell l hl) y R) m (B.ψ t) ≤ H

end ThermalCrystals.Interacting
