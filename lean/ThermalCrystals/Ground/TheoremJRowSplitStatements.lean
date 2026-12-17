import ThermalCrystals.Ground.TheoremJIdentificationStatements
import ThermalCrystals.Ground.MixedPointValueHolderStatement
import ThermalCrystals.Ground.TheoremJTestedEquationStatements

/-!
# Theorem J (I-R′): the row split data

`TheoremJRowSplit`: the row data of `TheoremJRowLimit`, with every instance other than `(k; Ξ)`
carried by its witness and its continuity only.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

end GroundCell

/-- **Row splitting data**: the fields of `TheoremJRowLimit`, where the instances `AΞ`, `E^R_bΞ`,
`T_jΞ` and the pair instances carry only their witnesses and continuity; their equation halves
come from (R-inst). -/
structure TheoremJRowSplit {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    {p_R : (_ : M.Site) × (Fin 3 → ℤ)} {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3}
    {δ δ₀ s₁ : ℝ} {B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁} {η : NeutralSmear}
    {r_obs : ℝ} (T : TheoremJTests B η r_obs) (Z ζ L : ℝ) where
  -- the instance (k; Ξ)
  aΞ : Chart k → ℂ
  gΞ : Chart k → ℂ
  instΞ : TheoremJInstanceData k Z ζ L aΞ gΞ
  witΞ : TheoremJWitness T k L aΞ
  -- row 1
  C : ℂ
  -- row 2
  aA : Chart k → ℂ
  contA : ContinuousOn aA (ball 0 L)
  witA : TheoremJWitness T k L aA
  -- row 3
  aE : Fin 3 → Chart k → ℂ
  contE : ∀ b, ContinuousOn (aE b) (ball 0 L)
  witE : ∀ b, TheoremJWitness T k L (aE b)
  σ : Fin 3 → Fin 3 → Chart k → ℂ
  σ_cont : ∀ b c, ContinuousOn (σ b c) (ball 0 L)
  σ_gain : ∀ b c, CentredGain (σ b c)
  w : Phys → ℂ
  Cw : ℝ
  w_cont : Continuous w
  w_bound : ∀ y : Phys, ‖w y‖ ≤ Cw * ‖y‖
  r₃ : Chart k → ℂ
  C₃ : ℝ
  r₃_cont : ContinuousOn r₃ (ball 0 L)
  r₃_bound : ∀ z ∈ ball (0 : Chart k) L, ‖r₃ z‖ ≤ C₃ * ‖z.2‖ ^ 3 * ‖z.1‖ ^ (3/2 : ℝ)
  -- row 4
  n₀ : ℕ
  e₀ : Fin n₀ → ℕ
  c₀ : Fin n₀ → ℂ
  a₀ : (i : Fin n₀) → Chart (e₀ i) → ℂ
  e₀_le : ∀ i, e₀ i ≤ k
  cont₀ : ∀ i, ContinuousOn (a₀ i) (ball 0 L)
  wit₀ : ∀ i, TheoremJWitness T (e₀ i) L (a₀ i)
  n₁ : ℕ
  e₁ : Fin n₁ → ℕ
  p₁ : Fin n₁ → Phys → ℂ
  a₁ : (i : Fin n₁) → Chart (e₁ i) → ℂ
  e₁_le : ∀ i, e₁ i ≤ k
  cont₁ : ∀ i, ContinuousOn (a₁ i) (ball 0 L)
  wit₁ : ∀ i, TheoremJWitness T (e₁ i) L (a₁ i)
  Cp : ℝ
  p₁_cont : ∀ i, Continuous (p₁ i)
  p₁_lip : ∀ i (y : Phys), ‖p₁ i y - p₁ i 0‖ ≤ Cp * ‖y‖
  n₂ : ℕ
  q₂ : Fin n₂ → ℝ
  h₂ : Fin n₂ → Chart k → ℂ
  q₂_ge : ∀ i, 2 ≤ q₂ i
  h₂_cont : ∀ i, ContinuousOn (h₂ i) (ball 0 L)
  h₂_gain : ∀ i, CentredGain (h₂ i)
  -- row 5
  f₅ : Chart k → ℂ
  ε : ℝ
  ε_nonneg : 0 ≤ ε
  ε_lt : ε < 1/2
  C₅ : ℝ
  f₅_cont : ContinuousOn f₅ (ball 0 L)
  f₅_bound : ∀ z ∈ ball (0 : Chart k) L, ‖f₅ z‖ ≤ C₅ * ‖z.1‖ ^ (4 - ε) ∧
    ‖f₅ z - f₅ (z.1, 0)‖ ≤ C₅ * ‖z.1‖ ^ (4 - ε) * ‖z.2‖ ^ (1/2 : ℝ)
  -- row 6
  E : Fin 3 → Phys → ℝ
  E₀ : Fin 3 → ℝ
  H : Fin 3 → Fin 3 → ℝ
  Q : Fin 3 → Phys → ℝ
  ψ : Fin 3 → Phys → ℂ
  φ : Fin 3 → Phys → ℂ
  βψ : Fin 3 → Fin 3 → ℂ
  βφ : Fin 3 → Fin 3 → ℂ
  ρψ : Fin 3 → Chart k → ℂ
  ρφ : Fin 3 → Chart k → ℂ
  pair : PairFieldExpansion E E₀ H Q
  cuspψ : ∀ i, CuspData ζ (ψ i) (βψ i)
  cuspφ : ∀ a, CuspData ζ (φ a) (βφ a)
  ρψ_cont : ∀ i, ContinuousOn (ρψ i) (ball 0 L)
  ρψ_gain : ∀ i, CentredGain (ρψ i)
  ρφ_cont : ∀ a, ContinuousOn (ρφ a) (ball 0 L)
  ρφ_gain : ∀ a, CentredGain (ρφ a)
  -- the splitting of (32) for (k; Ξ)
  split : ∀ z ∈ ball (0 : Chart k) L, gΞ z =
    C * aΞ z + (-aA z) +
    -((∑ b : Fin 3, (z.2 b : ℂ) * aE b z) +
        (∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * σ b c z) +
        w z.2 * aΞ z + r₃ z) +
    ((∑ i : Fin n₀, c₀ i * radialTransfer (e₀ i) k (a₀ i) z) +
      (∑ i : Fin n₁, p₁ i z.2 * radialTransfer (e₁ i) k (a₁ i) z) +
      (∑ i : Fin n₂, (‖z.1‖ ^ q₂ i : ℝ) * h₂ i z)) +
    f₅ z +
    ((-(2*(k:ℝ)+3)⁻¹ * ‖z.1‖ ^ 2 * Real.exp (-(Z/((k:ℝ)+2)) * ‖z.1‖) : ℝ) : ℂ) *
      ((∑ i : Fin 3, (E i z.2 : ℂ) * (ψ i z.2 + ρψ i z)) + ∑ a : Fin 3, (φ a z.2 + ρφ a z))

section
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {p_R : (_ : M.Site) × (Fin 3 → ℤ)}
  {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3} {δ δ₀ s₁ : ℝ}
  {B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁} {η : NeutralSmear} {r_obs : ℝ}

end

end ThermalCrystals.Ground
