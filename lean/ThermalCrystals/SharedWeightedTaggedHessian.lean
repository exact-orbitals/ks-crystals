import ThermalCrystals.SharedTaggedHessianCountAbsorption

/-! # The weighted tagged Hessian of the physical Gibbs columns

This file states the **Weighted Hessian lemma (B)**,
the common physical estimate:

    Σ_K K Tr[(1−Δ)² θ γ_{G_K} θ] ≤ C_θ,

for each fixed smooth cutoff `θ` on a fixed chart, where `G_K` are the padded
dyadic count gates of a fixed macroscopic count selector. Summing over the
dyadic gates, the gate weight `K` is equivalent (up to constants) to the count
weight `1 + n` of the fixed enlarged patch. (B) is proved with the
count-dependent tag-to-anchor separation `h = h₀ K^(−3/2)`, the finite pure
number moment and the *unweighted* gated neutral field energy only, closed by
the scalar absorption `A_L ≤ C(1+√A_L)`.

The statement below is the physical, sharp-count form used by the short-force
argument: the weighted
directional `H²` density of the tag amplitude, with weight `(1+n_U)^m` where
`n_U` is the sharp number of electrons in a fixed window `U`, on a fixed chart
cutoff `θ` around an arbitrary physical centre `y`. (B) itself is the
exponent `m = 1`; the same argument with `h = h₀ K^(−(m+2)/2)` gives every
fixed `m` (the polynomial losses are paid by the exponential count moment).
-/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate

/-- The weighted directional `H²` density of the tags of one column `u`:
for every tag `i`, the tag cutoff `θ(xᵢ)` times the window count weight
`(1 + n_U)^m` times `|u|² + Σ_j |∂_{i,j} u|² + Σ_j |∂²_{i,j} u|²`
(the tag amplitude, its tag gradient and its diagonal tag Hessian). -/
def weightedTagH2 (S : Lattice) {N : ℕ} (θ : Cell → ℝ) (U : Set Cell) (m : ℕ)
    (u : SpaceSpinL2 S N) : ℝ :=
  ∑ i, ∫ q, θ (q i).1 * (1 + taggedCount U q)^m *
    (‖u q‖^2 + ∑ j, ‖WardPilot.first S u i j q‖^2 + ∑ j, ‖WardPilot.second S u i j q‖^2)
    ∂fermionConfigMeasure S N

/-- **Weighted Hessian lemma (B), physical form, exponent `m`.**
For every tag cutoff radius `a > 0` and every count window radius `R > 0`
there is a constant `H` such that, eventually in the supercell size, for
every Gibbs cell `B`, every physical centre `y` and every finite truncation
`J` of the Gibbs columns,

    Σ_{t<J} p_t Σ_i ∫ θ_{y,a}(xᵢ) (1 + n_{W(y,R)})^m
        (|ψ_t|² + |∇ᵢψ_t|² + Σ_j |∂²_{i,j}ψ_t|²) ≤ H,

where `θ_{y,a} = physicalCountProfile S y a` (the smooth ball count about `y`,
one on the ball of radius `a`, supported in the ball of radius `2a`) and
`W(y,R) = countWindow S y R` (the projected closed ball of radius `2R`).

This is the Weighted Hessian lemma (B), with claim (A) and the integration by
parts before it. It is an estimate of this development, not a citation. -/
def GibbsWeightedTaggedHessian (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl)
    (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        weightedTagH2 (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
          (countWindow (Λ.supercell l hl) y R) m (B.ψ t) ≤ H

end ThermalCrystals.PhysicalBoundary
