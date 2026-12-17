import ThermalCrystals.Ground.TheoremJProducerStatements

/-!
# Theorem J: definitions for the identification input

* `TheoremJAdmissible`: a test sequence `Θ_n` as in Lemma A: uniformly bounded in the
  frozen form carrier, supported (with the test's interior margin) where the sharp two-hole symbol
  at reduced scale `16δ/l` equals one, so every spectator is at distance at least `32δ` from both
  centres, and the count and field symbols are at most `K₁`.
* `TheoremJWitness`: a function on the degree-`d` chart is an almost-everywhere limit, along some
  subsequence, of the tested scalars `⟨Θ_n, a_d^{a'}⟩` of an admissible test sequence.
* `TheoremJScalarLimit`: a witnessed limit that is `X`-radial, vanishes on the axis and has the
  centred gain.
* `TheoremJRowLimit`: row limit data: the fields of `TheoremJLimitData`, where every Lemma A
  instance carries only its equation, continuity and source classes (`TheoremJInstanceData`)
  together with a witness that its scalar is a limit of tested scalars.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport GateKinetic

/-! ## 1. Admissible test sequences and witnessed limits -/

section
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {p_R : (_ : M.Site) × (Fin 3 → ℤ)}
  {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3} {δ δ₀ s₁ : ℝ}
  {B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁} {η : NeutralSmear} {r_obs : ℝ}

/-- **Admissible test sequence**. `Θ_n` is the evaluation of a frozen-form
vector of norm at most `C`, and almost everywhere on its support the configuration lies where
the sharp two-hole symbol at reduced scale `16δ/l` equals one (every spectator at distance at
least `32δ` from both centres), with the interior margin of
`PhysicalNormingTest.support`, and the count and field symbols are at most `K₁`. -/
def TheoremJAdmissible (T : TheoremJTests B η r_obs) (C : ℝ)
    (Θ : (n : ℕ) → ColumnSpace' (Λ.supercell (B.seq.size (T.φ n)) (B.seq.size_pos (T.φ n)))
      (M.q * B.seq.size (T.φ n) ^ 3 - 2)) : Prop :=
  ∀ n,
    let l := B.seq.size (T.φ n)
    let S := Λ.supercell l (B.seq.size_pos (T.φ n))
    let X := cellPoint S c
    let Y := cellPoint S (crystalNucleus M p_R)
    let bm := 16 * δ / (l : ℝ)
    (∃ θ : (T.form n).Carrier, (T.form n).evaluation θ = Θ n ∧ ‖θ‖ ≤ C) ∧
    ∀ᵐ p ∂columnMeasure' S (M.q * l ^ 3 - 2), Θ n p ≠ 0 →
      twoHoleSymbol X Y bm (M.q * l ^ 3 - 2) p = 1 ∧
      (∀ p' : ColumnIndex' (M.q * l ^ 3 - 2), (∀ j, dist (p.2.2.2 j).1 (p'.2.2.2 j).1 < bm) →
        twoHoleSmooth X Y (bm / 4) (M.q * l ^ 3 - 2) p' = 1) ∧
      (B.seq.ensemble (T.φ n)).twoHoleCountSymbol c (crystalNucleus M p_R) p ≤ T.K₁ ∧
      (B.seq.ensemble (T.φ n)).twoHoleFieldSymbol η c (crystalNucleus M p_R) (centreCharge M c)
        (M.charge p_R.1) r_obs p ≤ T.K₁

/-- **Witnessed limit.** `a` on the degree-`d` chart (`d ≤ k`) is the almost-everywhere limit on
`ball 0 L`, along a subsequence `ψ`, of the tested scalars `⟨Θ_n, a_d^{a'}⟩` of an admissible
test sequence `Θ` (harmonic index `a'`). -/
def TheoremJWitness (T : TheoremJTests B η r_obs) (d : ℕ) (L : ℝ) (a : Chart d → ℂ) : Prop :=
  d ≤ k ∧ ∃ (a' : Fin (2*d+1)) (C : ℝ)
    (Θ : (n : ℕ) → ColumnSpace' (Λ.supercell (B.seq.size (T.φ n)) (B.seq.size_pos (T.φ n)))
      (M.q * B.seq.size (T.φ n) ^ 3 - 2)),
    TheoremJAdmissible T C Θ ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ z ∂(volume.restrict (ball (0 : Chart d) L)), Tendsto
        (fun n => (B.seq.ensemble (T.φ (ψ n))).twoHoleTestedScalar (B.two (T.φ (ψ n))) c
          (crystalNucleus M p_R) d a' (Θ (ψ n)) z) atTop (𝓝 (a z))

end

/-! ## 2. The two halves of a Lemma A instance -/

/-- **Scalar limit properties** (Lemma A (i)–(ii)): `X`-radiality, zero axis trace, centred gain. -/
structure TheoremJScalarLimit (d : ℕ) (L : ℝ) (a : Chart d → ℂ) : Prop where
  radial : TagRadialOn a (ball 0 L)
  axis : ∀ y : Dim 1, ‖y‖ < L → a (0, y) = 0
  gain : CentredGain a

/-- **Equation half of an instance** ((I-eq) + (E3), Lemma A (iii)–(v)): the limit equation,
continuity, and the source classes. -/
structure TheoremJInstanceData (d : ℕ) (Z ζ L : ℝ) (a g : Chart d → ℂ) : Prop where
  pos : 0 < L
  eqn : WeakPoissonOn (ball 0 L) a (physicalSource Z ζ a g 0)
  cont : ContinuousOn a (ball 0 L)
  src : TheoremJSourceClasses d L g

/-! ## 3. Row limit data -/

/-- **Row limit data**: the fields of `TheoremJLimitData`, with
every Lemma A instance split into its equation half `TheoremJInstanceData` and a witness that its
scalar is a limit of tested scalars of an admissible test sequence (`Ξ`, `AΞ`, `E^R_bΞ`,
`T_jΞ`). -/
structure TheoremJRowLimit {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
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
  gA : Chart k → ℂ
  instA : TheoremJInstanceData k Z ζ L aA gA
  witA : TheoremJWitness T k L aA
  -- row 3
  aE : Fin 3 → Chart k → ℂ
  gE : Fin 3 → Chart k → ℂ
  instE : ∀ b, TheoremJInstanceData k Z ζ L (aE b) (gE b)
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
  g₀ : (i : Fin n₀) → Chart (e₀ i) → ℂ
  e₀_le : ∀ i, e₀ i ≤ k
  inst₀ : ∀ i, TheoremJInstanceData (e₀ i) Z ζ L (a₀ i) (g₀ i)
  wit₀ : ∀ i, TheoremJWitness T (e₀ i) L (a₀ i)
  n₁ : ℕ
  e₁ : Fin n₁ → ℕ
  p₁ : Fin n₁ → Phys → ℂ
  a₁ : (i : Fin n₁) → Chart (e₁ i) → ℂ
  g₁ : (i : Fin n₁) → Chart (e₁ i) → ℂ
  e₁_le : ∀ i, e₁ i ≤ k
  inst₁ : ∀ i, TheoremJInstanceData (e₁ i) Z ζ L (a₁ i) (g₁ i)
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

end ThermalCrystals.Ground
