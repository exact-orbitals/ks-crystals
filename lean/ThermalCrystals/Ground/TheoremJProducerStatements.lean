import ThermalCrystals.Ground.TheoremJPhysicalStatements
import ThermalCrystals.Ground.NormingPhysicalPackage

/-!
# Theorem J: norming tests along a bad sequence

* `TheoremJTests`: norming tests along a subsequence of volumes of a bad sequence, in the form of
  main's `PhysicalNormingTest` (NormingPhysicalPackage.lean), detecting the norming vector `w_i`
  with `ε = δ₀`, all constants uniform in the volume.
* `TheoremJTests.Ξ`, `TheoremJTests.scalar`, `TheoremJTests.hess`: the test vector `Ξ_n`, the
  tested scalar `a_{k,Ξ_n}` on the chart and the pair Hessian `H_L` at the `n`-th test volume.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport GateKinetic

/-! ## 1. The norming tests along a bad sequence -/

/-- **Norming tests along a bad sequence**. Along the subsequence `φ`
of volumes, a frozen exterior form `form n` (main's `NormingExteriorForm` with hole radius
`δF / l`, `0 < δF ≤ δ/2`, inside the form hole) and a `PhysicalNormingTest` at reduced mask
scale `16δ / l` (so the norming mask is the `32δ` mask of `leading`, inside the plateau of the
`8δ` mask `J₀`) with field gate `K`, wave time `τ`, bound `U` and detection level `ε = δ₀`,
against the norming vector `w_i` of the bad sequence. On the support of the test and of its
image, the count symbol `S` and field symbol `M` are at most `K₁`. The smear `η` and
the observation radius `r_obs` of `M` are parameters, so that a consumer can take
`(η, r_obs₀ + ρ)`; `K₁` and all other constants are chosen after them and before the volume. -/
structure TheoremJTests {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    {p_R : (_ : M.Site) × (Fin 3 → ℤ)} {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3}
    {δ δ₀ s₁ : ℝ} (B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁) (η : NeutralSmear)
    (r_obs : ℝ) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  K : ℝ
  K₁ : ℝ
  τ : ℝ
  U : ℝ
  δF : ℝ
  δF_pos : 0 < δF
  δF_le : δF ≤ δ / 2
  CF : ℝ
  form : (n : ℕ) →
    have hN' : M.q * B.seq.size (φ n) ^ 3 = (M.q * B.seq.size (φ n) ^ 3 - 2) + 2 := by
      have := B.two (φ n); omega
    (B.seq.ensemble (φ n)).NormingExteriorForm hN' (B.green (φ n))
      (cellPoint (Λ.supercell (B.seq.size (φ n)) (B.seq.size_pos (φ n))) c)
      (cellPoint (Λ.supercell (B.seq.size (φ n)) (B.seq.size_pos (φ n))) (crystalNucleus M p_R))
      (δF / (B.seq.size (φ n) : ℝ)) CF
  gate : (n : ℕ) → Fin 2 → Rep (M.q * B.seq.size (φ n) ^ 3 - 2)
  gated : (n : ℕ) →
    ColumnSpace' (Λ.supercell (B.seq.size (φ n)) (B.seq.size_pos (φ n)))
      (M.q * B.seq.size (φ n) ^ 3 - 2)
  test : (n : ℕ) → PhysicalNormingTest (form n) (16 * δ / (B.seq.size (φ n) : ℝ)) K τ δ₀ U
    (gate n) (gated n)
    ((B.seq.ensemble (φ n)).twoHoleNormingVector (B.two (φ n)) (B.green (φ n)) c
      (crystalNucleus M p_R) (centreCharge M c) (M.charge p_R.1) δ k b i)
  symbols : ∀ n, ∀ᵐ p ∂columnMeasure' (Λ.supercell (B.seq.size (φ n)) (B.seq.size_pos (φ n)))
      (M.q * B.seq.size (φ n) ^ 3 - 2),
    (form n).evaluation (test n).test p ≠ 0 ∨ (form n).evaluation (test n).image p ≠ 0 →
      (B.seq.ensemble (φ n)).twoHoleCountSymbol c (crystalNucleus M p_R) p ≤ K₁ ∧
      (B.seq.ensemble (φ n)).twoHoleFieldSymbol η c (crystalNucleus M p_R) (centreCharge M c)
        (M.charge p_R.1) r_obs p ≤ K₁

namespace TheoremJTests

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {p_R : (_ : M.Site) × (Fin 3 → ℤ)}
  {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3} {δ δ₀ s₁ : ℝ}
  {B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁} {η : NeutralSmear} {r_obs : ℝ}
  (T : TheoremJTests B η r_obs)

end TheoremJTests

end ThermalCrystals.Ground
