import ThermalCrystals.Ground.TheoremJStatements

/-!
# Theorem J: the limit layer

The scalar layer (TheoremJStatements.lean) states Lemma A
and the six rows of the degree-`k` source of `a = lim ⟨Ξ, a_k⟩` with the row
hypotheses in their final form (`TheoremJLemmaAOutput` for every Lemma A instance). This file
states the same theorem one step closer to the physics: every Lemma A instance enters through
its **inputs**, and every source through the three source classes.

* `TheoremJSourceClasses`: the limit source of one instance is a sum of
  - class A, `r^q c(y) h` with `q ≥ 0`, `c` Lipschitz at `y = 0` and `h` with the centred gain
    (the critical terms: the form term, power-zero Taylor terms, `C a`);
  - class B, `f` with `|f| ≤ C r^q` and `|f(X,y) − f(X,0)| ≤ C r^q s^{1/2}`, `q ≥ 2`
    (Taylor terms of power `≥ 2` and Taylor remainders, bounded in `H_y²`);
  - class C, `|f| ≤ C s r^{3/2}` (the `W_y` term after (C4)).
* `TheoremJInstance`: the inputs of one Lemma A instance `(d; Θ)` at the limit: the
  equation (32), continuity, `X`-radiality, the zero axis trace (C4), the centred gain of the
  scalar itself ((C1) + (E2)), and the source classes.
* `TheoremJLimitData`: the instance `(k; Ξ)`, the instances that the rows use
  (`(k; AΞ)`, `(k; E^R_bΞ)`, `(e; T_jΞ)`, `(e; Ξ)`), the remaining row data, and the splitting of
  the source of `(k; Ξ)` into the six rows.

`theoremJ_limit_statement` concludes `cornerParent_theoremJ` for `a = Π₁ a_{k,Ξ}` from these
data and the norming `Re u_i ≥ δ₀²/8`. The passage from the finite-volume physical scalars to
these limit data is the physical layer (TheoremJPhysicalStatements.lean).

All statements are on the chart `ball 0 L` of `AxisBootstrap.Chart d` (product ball), with
`r = ‖z.1‖`, `s = ‖z.2‖`, `T = radius z`, as in TheoremJStatements.lean.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap

/-! ## 1. Source classes -/

/-- **Source classes**. The limit source `g` of one Lemma A instance is, on
the chart ball, a sum of class A terms `r^{q} c(y) h(X, y)` (`q ≥ 0`, `c` continuous and
Lipschitz at `0`, `h` continuous with the centred gain), class B terms (`q ≥ 2`, bounded by
`C r^q` and `y`-Hölder at `0` with constant `C r^q`) and class C terms (`|f| ≤ C s r^{3/2}`). -/
structure TheoremJSourceClasses (d : ℕ) (L : ℝ) (g : Chart d → ℂ) : Prop where
  split : ∃ (nA nB nC : ℕ) (qA : Fin nA → ℝ) (cA : Fin nA → Phys → ℂ) (hA : Fin nA → Chart d → ℂ)
      (qB : Fin nB → ℝ) (fB : Fin nB → Chart d → ℂ) (fC : Fin nC → Chart d → ℂ) (Cc CB CC : ℝ),
    (∀ z ∈ ball (0 : Chart d) L, g z =
      (∑ i : Fin nA, ((‖z.1‖ ^ qA i : ℝ) : ℂ) * cA i z.2 * hA i z) +
      (∑ i : Fin nB, fB i z) + ∑ i : Fin nC, fC i z) ∧
    (∀ i, 0 ≤ qA i) ∧ (∀ i, Continuous (cA i)) ∧ (∀ i (y : Phys), ‖cA i y - cA i 0‖ ≤ Cc * ‖y‖) ∧
    (∀ i, ContinuousOn (hA i) (ball 0 L)) ∧ (∀ i, CentredGain (hA i)) ∧
    (∀ i, 2 ≤ qB i) ∧ (∀ i, ContinuousOn (fB i) (ball 0 L)) ∧
    (∀ i, ∀ z ∈ ball (0 : Chart d) L, ‖fB i z‖ ≤ CB * ‖z.1‖ ^ qB i ∧
      ‖fB i z - fB i (z.1, 0)‖ ≤ CB * ‖z.1‖ ^ qB i * ‖z.2‖ ^ (1/2 : ℝ)) ∧
    (∀ i, ContinuousOn (fC i) (ball 0 L)) ∧
    (∀ i, ∀ z ∈ ball (0 : Chart d) L, ‖fC i z‖ ≤ CC * ‖z.2‖ * ‖z.1‖ ^ (3/2 : ℝ))

/-! ## 2. One Lemma A instance at the limit -/

/-- **Inputs of one Lemma A instance** `(d; Θ)` at the limit: `a = lim ⟨Θ, a_d⟩` and
its limit source `g`.
* `eqn`: (32) in the limit on the whole chart ball ((I-eq) + (E3));
* `cont`, `radial`: (E3), locally uniform limits of continuous `X`-radial scalars;
* `axis`: (i), `a(0, y) = 0`, from (C4);
* `gain`: (ii), the centred gain of `a`, from (C1) + (E2) and the gauges;
* `src`: (iii)–(v), the source classes. -/
structure TheoremJInstance (d : ℕ) (Z ζ L : ℝ) (a g : Chart d → ℂ) : Prop where
  pos : 0 < L
  eqn : WeakPoissonOn (ball 0 L) a (physicalSource Z ζ a g 0)
  cont : ContinuousOn a (ball 0 L)
  radial : TagRadialOn a (ball 0 L)
  axis : ∀ y : Dim 1, ‖y‖ < L → a (0, y) = 0
  gain : CentredGain a
  src : TheoremJSourceClasses d L g

/-! ## 3. The limit data of Theorem J -/

/-- **Limit data of Theorem J** at degree `k`, on the chart `ball 0 L`.

* `aΞ`, `gΞ`: the instance `(k; Ξ)`;
* row 1: the constant `C` of (32);
* row 2: the instance `(k; AΞ)`; Lemma FP identifies `q[Ξ, a_k]` with `a_{k,AΞ}`;
* row 3: the instances `(k; E^R_bΞ)`, the quadratic coefficients `σ_{bc}` (continuous, centred
  gain), the scalar `w(y)` with `|w(y)| ≤ C s`, and the remainder `r₃` with `|r₃| ≤ C s³ r^{3/2}`;
* row 4: the power-zero instances `(e₀ᵢ; T_{jᵢ}Ξ)` with constants `c₀ᵢ`, the pair instances
  `(e₁ᵢ; Ξ)` with coefficients `p₁ᵢ(y)` Lipschitz at `0`, and the power-`≥ 2` terms `r^{q₂ᵢ} h₂ᵢ`
  with `h₂ᵢ` continuous with the centred gain;
* row 5: `f₅` with `|f₅| ≤ C r^{4−ε}` and `|f₅(X,y) − f₅(X,0)| ≤ C r^{4−ε} s^{1/2}`;
* row 6: the data of `theoremJ_row6_statement` (pair field, cusp data of `π_Ξ` and `π_{E^c_aΞ}`,
  centred remainders `ρ`);
* `split`: (32) for `(k; Ξ)` read as `g = row 1 + … + row 6` on the chart ball. -/
structure TheoremJLimitData (k : ℕ) (Z ζ L : ℝ) where
  -- the instance (k; Ξ)
  aΞ : Chart k → ℂ
  gΞ : Chart k → ℂ
  instΞ : TheoremJInstance k Z ζ L aΞ gΞ
  -- row 1
  C : ℂ
  -- row 2
  aA : Chart k → ℂ
  gA : Chart k → ℂ
  instA : TheoremJInstance k Z ζ L aA gA
  -- row 3
  aE : Fin 3 → Chart k → ℂ
  gE : Fin 3 → Chart k → ℂ
  instE : ∀ b, TheoremJInstance k Z ζ L (aE b) (gE b)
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
  inst₀ : ∀ i, TheoremJInstance (e₀ i) Z ζ L (a₀ i) (g₀ i)
  n₁ : ℕ
  e₁ : Fin n₁ → ℕ
  p₁ : Fin n₁ → Phys → ℂ
  a₁ : (i : Fin n₁) → Chart (e₁ i) → ℂ
  g₁ : (i : Fin n₁) → Chart (e₁ i) → ℂ
  e₁_le : ∀ i, e₁ i ≤ k
  inst₁ : ∀ i, TheoremJInstance (e₁ i) Z ζ L (a₁ i) (g₁ i)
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

/-- `u = H π_Ξ(0)` of the limit data. -/
def TheoremJLimitData.u {k : ℕ} {Z ζ L : ℝ} (D : TheoremJLimitData k Z ζ L) : Fin 3 → ℂ :=
  theoremJ_u D.H D.ψ

/-- `α = β₁ + β₂` of the limit data. -/
def TheoremJLimitData.α {k : ℕ} {Z ζ L : ℝ} (D : TheoremJLimitData k Z ζ L) : Fin 3 → ℂ :=
  theoremJ_alpha D.E₀ D.βψ D.βφ

/-! ## 4. The source classes give the Lemma A source inputs -/

/-- **Source classes ⇒ Lemma A source inputs.** A source in the three classes is locally
integrable, `O(T^{3/2})`, and its Π₁ is `o(T²)`. -/
def theoremJ_sourceClasses_statement : Prop :=
  ∀ (d : ℕ) (L : ℝ) (g : Chart d → ℂ), 0 < L → TheoremJSourceClasses d L g →
    LocallyIntegrableOn g (ball 0 L) ∧
    (g =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ)) ∧
    (chartPi1 g =o[𝓝 0] fun z => radius z ^ (2 : ℝ))

/-- **Instance ⇒ Lemma A input.** -/
def theoremJ_instance_statement : Prop :=
  ∀ (d : ℕ) (Z ζ L : ℝ) (a g : Chart d → ℂ),
    TheoremJInstance d Z ζ L a g → TheoremJLemmaAInput d Z ζ L a g

/-! ## 5. Theorem J at the limit -/

/-- **Theorem J, limit layer.** From the limit data and the norming `Re u_i ≥ δ₀²/8`, the
projected limit `a = Π₁ a_{k,Ξ}` and `ρ = Π₁ g_{k,Ξ} − forcing` satisfy
`cornerParent_theoremJ`. -/
def theoremJ_limit_statement : Prop :=
  theoremJ_pi1_weakPoisson_statement → theoremJ_pi1_locallyIntegrable_statement →
  ∀ (k : ℕ) (Z ζ L : ℝ) (D : TheoremJLimitData k Z ζ L) (i : Fin 3) (δ₀ : ℝ),
    0 ≤ Z → 0 < ζ →
    δ₀ ^ 2 / 8 ≤ (D.u i).re →
    cornerParent_theoremJ k Z ζ L (chartPi1 D.aΞ)
      (fun z => chartPi1 D.gΞ z - cornerParent_forcing k Z ζ D.α D.u z) D.α D.u i δ₀

end ThermalCrystals.Ground
