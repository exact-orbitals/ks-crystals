import ThermalCrystals.Ground.CornerParentDefs
import ThermalCrystals.Ground.AngularProjection

/-!
# Theorem J: scalar-layer statements

Goal: `cornerParent_theoremJ` (CornerParentDefs.lean), the only input of
`cornerParent_dipole_eq_zero`.

The proof of Theorem J has two layers.

* **Scalar layer (this file).** Everything after the volume limit: the limit scalars
  `a_{d,Θ} = lim ⟨Θ, a_d⟩` on the lifted chart `Chart d = ℝ^{2d+3} × ℝ³`, their equations and
  envelopes. Here Lemma A is the axis bootstrap, and the six source
  rows of (35) each have an exact structure (which
  Lemma A instance it uses, projected or unprojected, which parity cancellation, which
  envelope). The assembly `theoremJ_assembly_statement` concludes `cornerParent_theoremJ`.
* **Limit layer (separate file, later).** The physical producer: for the two-hole columns of a
  bad `GroundSequence`, the tested scalars of the finite test list (Ξ, AΞ, E^R_bΞ, E^c_aΞ, T_jΞ,
  G^R_{bc}Ξ) converge, and their limits satisfy the scalar-layer hypotheses below. That layer
  consumes (I-eq), (I-col) = Theorem M, (C4), (C6), the norming test (TN), Lemmas Q and FP,
  (E1), (E2), (E3) and the envelope
  truncation.

The y-degree-one projection Π₁ is `partialWave 1` applied to each `X`-slice
(`chartPi1`). It is `0` at `y = 0` and equals `(3/4π)∫(ŷ·ω) f(X,|y|ω) dω` elsewhere. The Π₁
facts are taken here as the named Props `theoremJ_pi1_*_statement`.

Conventions are those of `cornerParent_theoremJ`: `k = m − 1`, `r = ‖z.1‖`, `s = ‖z.2‖`,
`T = AxisBootstrap.radius z`, `ball 0 L` is the product (sup-norm) ball, the equation
`WeakPoissonOn Ω a (physicalSource Z ζ a g 0)` is `(L_X + L_y) a = g` with
`L_X = −Δ_X/2 − Z/r`, `L_y = −Δ_y/2 − ζ/s`. The source `g` of a tested scalar is the right
side of (32): `g = C a − q[Θ, a_d] − ⟨W_yΘ, a_d⟩ − ⟨Θ, r^{−d}[BF]_d⟩`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap

/-! ## 1. Objects -/

/-- **Π₁ on the chart**: the y-degree-one partial wave (`partialWave 1`) of each `X`-slice. -/
def chartPi1 {d : ℕ} (u : Chart d → ℂ) (z : Chart d) : ℂ :=
  partialWave 1 (fun y : Phys => u (z.1, y)) z.2

/-- The fixed unit vector of the first tag space used to read an `X`-radial scalar as a
profile in `(r, y)`. -/
def chartUnit (e : ℕ) : Dim (2*e+1) := EuclideanSpace.single 0 1

/-- An `X`-radial scalar of the degree-`e` chart, read on the degree-`k` chart:
`(radialTransfer e k u)(X, y) = u(‖X‖ ê, y)`. Lower degrees `e < k` enter the degree-`k`
source of (32) this way. -/
def radialTransfer (e k : ℕ) (u : Chart e → ℂ) (z : Chart k) : ℂ :=
  u (‖z.1‖ • chartUnit e, z.2)

/-- Every `y`-sphere slice of `f` inside the chart ball is integrable for the sphere measure,
so that Π₁ is additive pointwise on such functions. -/
def SphereSliceIntegrable {d : ℕ} (f : Chart d → ℂ) (L : ℝ) : Prop :=
  ∀ X : Dim (2*d+1), ‖X‖ < L → ∀ s : ℝ, 0 ≤ s → s < L →
    Integrable (fun ω : sphere (0 : Phys) 1 => f (X, s • (ω : Phys))) sphMeasure

/-! ## 2. Π₁ facts, as statements -/

/-- Weak-Poisson transfer across both axes: Π₁ maps a weak solution of
`(L_X + L_y) a = g` on the chart ball to a weak solution of `(L_X + L_y) Π₁a = Π₁g`. -/
def theoremJ_pi1_weakPoisson_statement : Prop :=
  ∀ (d : ℕ) (Z ζ L : ℝ) (a g : Chart d → ℂ), 0 < L →
    ContinuousOn a (ball 0 L) → LocallyIntegrableOn g (ball 0 L) →
    WeakPoissonOn (ball 0 L) a (physicalSource Z ζ a g 0) →
    WeakPoissonOn (ball 0 L) (chartPi1 a) (physicalSource Z ζ (chartPi1 a) (chartPi1 g) 0)

/-- Π₁ preserves local integrability on the chart ball. -/
def theoremJ_pi1_locallyIntegrable_statement : Prop :=
  ∀ (d : ℕ) (L : ℝ) (g : Chart d → ℂ), 0 < L →
    LocallyIntegrableOn g (ball 0 L) → LocallyIntegrableOn (chartPi1 g) (ball 0 L)

/-- Π₁ preserves continuity on the chart ball, including at `y = 0`. -/
def theoremJ_pi1_continuousOn_statement : Prop :=
  ∀ (d : ℕ) (L : ℝ) (a : Chart d → ℂ), 0 < L →
    ContinuousOn a (ball 0 L) → ContinuousOn (chartPi1 a) (ball 0 L)

/-! ## 3. Lemma A -/

/-- **Inputs of Lemma A** for one tested scalar `a = lim ⟨Θ, a_d⟩` with source `g`.
* `eqn`: (32) in the limit, on the whole chart ball (I-eq + E3);
* `cont`, `radial`: (E3) uniform convergence of the radial scalars;
* `axis`: (i), `a(0, y) = 0`, from (C4);
* `bound`: (ii), `a = O(T^{3/2})`, from (C1) + (E2);
* `srcBound`, `srcGain`: (iii)–(v), `g = O(T^{3/2})` and `Π₁g = o(T²)`, pointwise for the
  everywhere representative of `g` (envelope truncation). -/
structure TheoremJLemmaAInput (d : ℕ) (Z ζ L : ℝ) (a g : Chart d → ℂ) : Prop where
  pos : 0 < L
  eqn : WeakPoissonOn (ball 0 L) a (physicalSource Z ζ a g 0)
  cont : ContinuousOn a (ball 0 L)
  radial : TagRadialOn a (ball 0 L)
  axis : ∀ y : Dim 1, ‖y‖ < L → a (0, y) = 0
  srcInt : LocallyIntegrableOn g (ball 0 L)
  bound : a =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ)
  srcBound : g =O[𝓝 0] fun z => radius z ^ (3/2 : ℝ)
  srcGain : chartPi1 g =o[𝓝 0] fun z => radius z ^ (2 : ℝ)

/-- **Conclusions of Lemma A**: the unprojected bound `a = O(T^{13/4})`, and the
projected scalar `Π₁a` is continuous, `X`-radial, odd, zero on the axis, `o(T⁴)`, and solves
the projected equation on the whole chart ball. -/
structure TheoremJLemmaAOutput (d : ℕ) (Z ζ L : ℝ) (a g : Chart d → ℂ) : Prop where
  unprojected : a =O[𝓝 0] fun z => radius z ^ (13/4 : ℝ)
  projected : chartPi1 a =o[𝓝 0] fun z => radius z ^ (4 : ℝ)
  cont : ContinuousOn (chartPi1 a) (ball 0 L)
  radial : TagRadialOn (chartPi1 a) (ball 0 L)
  odd : ∀ z ∈ ball (0 : Chart d) L, chartPi1 a (-z) = -chartPi1 a z
  axis : ∀ y : Dim 1, ‖y‖ < L → chartPi1 a (0, y) = 0
  eqn : WeakPoissonOn (ball 0 L) (chartPi1 a) (physicalSource Z ζ (chartPi1 a) (chartPi1 g) 0)

/-- **Lemma A.** The noncritical axis bootstrap `3/2 → 12/5 → 13/4` (zero axial
trace) and the critical case `ℓ = 4` for Π₁a, given the Π₁ facts. -/
def theoremJ_lemmaA_statement : Prop :=
  theoremJ_pi1_weakPoisson_statement → theoremJ_pi1_continuousOn_statement →
  theoremJ_pi1_locallyIntegrable_statement →
  ∀ (d : ℕ) (Z ζ L : ℝ) (a g : Chart d → ℂ),
    TheoremJLemmaAInput d Z ζ L a g → TheoremJLemmaAOutput d Z ζ L a g

/-! ## 4. The six source rows of (35) -/

/-- Envelope of a scalar with the dipole gain of (E1)+(E2): `Π₁ f = o(r^{3/2} s^{1/2})`.
For `f = lim ⟨Θ, a_e⟩` with `e ≤ k` this is source class (ii) followed by (E1). -/
def DipoleGain {d : ℕ} (f : Chart d → ℂ) : Prop :=
  chartPi1 f =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ)

/-- Centred `y`-Hölder gain: `f(X, y) − f(X, 0) = o(r^{3/2} s^{1/2})` and `f = o(r^{3/2})`. This
is `‖f(r, ·)‖_{H_y²} = o(r^{3/2})` read pointwise through `H² ⊂ C^{0,1/2}`. -/
structure CentredGain {d : ℕ} (f : Chart d → ℂ) : Prop where
  small : f =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ)
  holder : (fun z => f z - f (z.1, 0)) =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ)

/-- **Row 1**: `C a_{k,Ξ}`. Π₁ is `o(T⁴)` by Lemma A `(k; Ξ)`. -/
def theoremJ_row1_statement : Prop :=
  ∀ (k : ℕ) (Z ζ L : ℝ) (C : ℂ) (aΞ gΞ : Chart k → ℂ),
    TheoremJLemmaAOutput k Z ζ L aΞ gΞ →
    chartPi1 (fun z => C * aΞ z) =o[𝓝 0] fun z => radius z ^ (4 : ℝ)

/-- **Row 2**: the form term `q[Ξ, a_k] = ⟨AΞ, a_k⟩` (Lemma FP, limit layer)
enters as `−a_{k,AΞ}`; Π₁ is `o(T⁴)` by Lemma A `(k; AΞ)`. -/
def theoremJ_row2_statement : Prop :=
  ∀ (k : ℕ) (Z ζ L : ℝ) (aA gA : Chart k → ℂ),
    TheoremJLemmaAOutput k Z ζ L aA gA →
    chartPi1 (fun z => -aA z) =o[𝓝 0] fun z => radius z ^ (4 : ℝ)

/-- **Row 3**: `−⟨W_yΞ, a_k⟩` with `W_y = E^R·y + ½ y·G^R·y + w(y) + ρ₃`:
* linear: `Σ_b y_b a_{k,E^R_bΞ}`, Lemma A `(k; E^R_bΞ)` **unprojected**;
* quadratic: `Σ_{b,c} y_b y_c σ_{bc}`, `σ_{bc} = ½ lim⟨G^R_{bc}Ξ, a_k⟩` with the centred gain;
  `y_b y_c σ_{bc}(X, 0)` is even and Π₁ kills it (not a Lemma A instance);
* scalar: `w(y) a_{k,Ξ}` with `|w(y)| ≤ C s`, Lemma A `(k; Ξ)` unprojected;
* remainder `r₃` with `|r₃| ≤ C s³ r^{3/2}`.
The pieces are continuous on the chart ball. Conclusion: Π₁ of the row is `o(T⁴)`. -/
def theoremJ_row3_statement : Prop :=
  ∀ (k : ℕ) (Z ζ L : ℝ) (aE gE : Fin 3 → Chart k → ℂ) (σ : Fin 3 → Fin 3 → Chart k → ℂ)
    (w : Phys → ℂ) (aΞ gΞ r₃ : Chart k → ℂ) (Cw C₃ : ℝ), 0 < L →
    (∀ b, TheoremJLemmaAOutput k Z ζ L (aE b) (gE b)) → (∀ b, ContinuousOn (aE b) (ball 0 L)) →
    (∀ b c, ContinuousOn (σ b c) (ball 0 L)) → (∀ b c, CentredGain (σ b c)) →
    TheoremJLemmaAOutput k Z ζ L aΞ gΞ → ContinuousOn aΞ (ball 0 L) →
    Continuous w → (∀ y : Phys, ‖w y‖ ≤ Cw * ‖y‖) →
    ContinuousOn r₃ (ball 0 L) → (∀ z ∈ ball (0 : Chart k) L, ‖r₃ z‖ ≤ C₃ * ‖z.2‖ ^ 3 * ‖z.1‖ ^ (3/2 : ℝ)) →
    chartPi1 (fun z => -((∑ b : Fin 3, (z.2 b : ℂ) * aE b z) +
        (∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * σ b c z) +
        w z.2 * aΞ z + r₃ z)) =o[𝓝 0] fun z => radius z ^ (4 : ℝ)

/-- **Row 4**: lower degrees `e ≤ k` in the `B` term, read on the degree-`k`
chart by `radialTransfer`:
* power zero, spectator part: `c_i a_{e_i, T_{j_i}Ξ}`, Lemma A `(e_i; T_{j_i}Ξ)` **projected**;
* power zero, pair part: `p_i(y) a_{e_i,Ξ} = p_i(0) a_{e_i,Ξ} + (p_i(y) − p_i(0)) a_{e_i,Ξ}`,
  Lemma A `(e_i; Ξ)` projected for the first and unprojected (with `|p_i(y) − p_i(0)| ≤ C s`)
  for the second;
* power `≥ 2` (other Taylor terms and the Taylor remainder after `J₀`): `r^{q_i} h_i` with
  `q_i ≥ 2` and `h_i` with the dipole gain (E1)+(E2).
The Ewald term tends to zero and is absent from the limit. Conclusion: Π₁ is `o(T⁴)`. -/
def theoremJ_row4_statement : Prop :=
  ∀ (k : ℕ) (Z ζ L : ℝ) (n₀ n₁ n₂ : ℕ)
    -- spectator part
    (e₀ : Fin n₀ → ℕ) (c₀ : Fin n₀ → ℂ) (a₀ g₀ : (i : Fin n₀) → Chart (e₀ i) → ℂ)
    -- pair part
    (e₁ : Fin n₁ → ℕ) (p₁ : Fin n₁ → Phys → ℂ) (a₁ g₁ : (i : Fin n₁) → Chart (e₁ i) → ℂ)
    (Cp : ℝ)
    -- power ≥ 2 part
    (q₂ : Fin n₂ → ℝ) (h₂ : Fin n₂ → Chart k → ℂ), 0 < L →
    (∀ i, e₀ i ≤ k) → (∀ i, TheoremJLemmaAOutput (e₀ i) Z ζ L (a₀ i) (g₀ i)) →
    (∀ i, ContinuousOn (a₀ i) (ball 0 L)) →
    (∀ i, e₁ i ≤ k) → (∀ i, TheoremJLemmaAOutput (e₁ i) Z ζ L (a₁ i) (g₁ i)) →
    (∀ i, ContinuousOn (a₁ i) (ball 0 L)) →
    (∀ i, Continuous (p₁ i)) → (∀ i (y : Phys), ‖p₁ i y - p₁ i 0‖ ≤ Cp * ‖y‖) →
    (∀ i, 2 ≤ q₂ i) → (∀ i, ContinuousOn (h₂ i) (ball 0 L)) → (∀ i, DipoleGain (h₂ i)) →
    chartPi1 (fun z =>
        (∑ i : Fin n₀, c₀ i * radialTransfer (e₀ i) k (a₀ i) z) +
        (∑ i : Fin n₁, p₁ i z.2 * radialTransfer (e₁ i) k (a₁ i) z) +
        (∑ i : Fin n₂, (‖z.1‖ ^ q₂ i : ℝ) * h₂ i z))
      =o[𝓝 0] fun z => radius z ^ (4 : ℝ)

/-- **Row 5**: degree `m` with Taylor degree `j ≥ 3`, the Taylor remainder
after `J₀` on degree `m`, and the high part `E_{m+1}F`: each is `r⁴` or `r^{4−ε}` times a scalar
bounded in `H_y²` uniformly in `r` ((C2), (C3), (C6)); after (E1) `Π₁ = O(r^{4−ε} s^{1/2})`,
`0 ≤ ε < 1/2`. The term `(e, j) = (m, 2)` vanishes by parity (limit layer). -/
def theoremJ_row5_statement : Prop :=
  ∀ (k : ℕ) (f : Chart k → ℂ) (ε : ℝ), 0 ≤ ε → ε < 1/2 →
    (chartPi1 f =O[𝓝 0] fun z => ‖z.1‖ ^ (4 - ε) * ‖z.2‖ ^ (1/2 : ℝ)) →
    chartPi1 f =o[𝓝 0] fun z => radius z ^ (4 : ℝ)

/-- The `y`-data of one scalar `ψ` of row 6 (`ψ = π_Ξ` componentwise, or
`ψ = π_{E^c_aΞ, a}`): continuity; the mean cusp `ψ₀(s) = ψ(0)(1 − ζs) + O(s²)`; the dipole cusp
`Π₁ψ = (β·y)(1 − ζs/2) + O(s^{5/2})` (`physical_partialWave_{mean,dipole}_cusp`, from
`(28)` tested on the corresponding Q-test); and the degree-`≥ 2` part `O(s^{3/2})` (from
`e^{ζs}ψ ∈ C^{1,1/2}`). -/
structure CuspData (ζ : ℝ) (ψ : Phys → ℂ) (β : Fin 3 → ℂ) : Prop where
  cont : Continuous ψ
  mean : (fun y => partialWave 0 ψ y - (1 - ζ * ‖y‖ : ℝ) • ψ 0) =O[𝓝 0] fun y => ‖y‖ ^ (2 : ℝ)
  dipole : (fun y => partialWave 1 ψ y - (1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole β y)
    =O[𝓝 0] fun y => ‖y‖ ^ (5/2 : ℝ)
  rest : (fun y => ψ y - partialWave 0 ψ y - partialWave 1 ψ y) =O[𝓝 0] fun y => ‖y‖ ^ (3/2 : ℝ)

/-- The pair field near `y = 0`: `E(y) = E₀ − H y + Q(y) + O(s³)` with `H` the pair Hessian
(symmetric) and `Q` even and quadratic. Components are real. -/
structure PairFieldExpansion (E : Fin 3 → Phys → ℝ) (E₀ : Fin 3 → ℝ)
    (H : Fin 3 → Fin 3 → ℝ) (Q : Fin 3 → Phys → ℝ) : Prop where
  cont : ∀ i, Continuous (E i)
  symm : ∀ i j, H i j = H j i
  quad_even : ∀ i (y : Phys), Q i (-y) = Q i y
  quad_bound : ∃ C, ∀ i (y : Phys), |Q i y| ≤ C * ‖y‖ ^ 2
  remainder : ∀ i, (fun y => E i y - (E₀ i - ∑ j : Fin 3, H i j * y j + Q i y))
    =O[𝓝 0] fun y => ‖y‖ ^ (3 : ℝ)

/-- `u = H π_Ξ(0)`. -/
def theoremJ_u (H : Fin 3 → Fin 3 → ℝ) (ψ : Fin 3 → Phys → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j : Fin 3, (H i j : ℂ) * ψ j 0

/-- `α = β₁ + β₂` with `β₁ = Σ_i E₀_i β(π_{Ξ,i})` and `β₂ = Σ_a β(π_{E^c_aΞ, a})`. -/
def theoremJ_alpha (E₀ : Fin 3 → ℝ) (βψ βφ : Fin 3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun b => (∑ i : Fin 3, (E₀ i : ℂ) * βψ i b) + ∑ a : Fin 3, βφ a b

/-- **Row 6, the u-term**: the leading coupling `e = m`, `j = 1`,
`−c_m r² [E_pair(y)·⟨Ξ, p(r,y)⟩ + Σ_a ⟨E^c_aΞ, p_a(r,y)⟩]` with
`⟨Θ, p(r,y)⟩ = e^{−κ_m r}[π_Θ(y) + ρ_Θ(r,y)]` and `ρ_Θ` with the centred gain. Then
`Π₁(row) − forcing = o(T⁴)` with `u = Hπ_Ξ(0)` and `α = β₁ + β₂`. Here `c_m = 1/(2k+3)` and
`κ_m = Z/(k+2)` as in `cornerParent_forcing`. -/
def theoremJ_row6_statement : Prop :=
  ∀ (k : ℕ) (Z ζ L : ℝ) (E : Fin 3 → Phys → ℝ) (E₀ : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ)
    (Q : Fin 3 → Phys → ℝ) (ψ φ : Fin 3 → Phys → ℂ) (βψ βφ : Fin 3 → Fin 3 → ℂ)
    (ρψ ρφ : Fin 3 → Chart k → ℂ),
    0 < L → PairFieldExpansion E E₀ H Q →
    (∀ i, CuspData ζ (ψ i) (βψ i)) → (∀ a, CuspData ζ (φ a) (βφ a)) →
    (∀ i, ContinuousOn (ρψ i) (ball 0 L)) → (∀ i, CentredGain (ρψ i)) →
    (∀ a, ContinuousOn (ρφ a) (ball 0 L)) → (∀ a, CentredGain (ρφ a)) →
    let c : ℝ := (2*(k:ℝ)+3)⁻¹
    let κ : ℝ := Z/((k:ℝ)+2)
    (fun z => chartPi1 (fun z' : Chart k =>
        ((-c * ‖z'.1‖ ^ 2 * Real.exp (-κ * ‖z'.1‖) : ℝ) : ℂ) *
          ((∑ i : Fin 3, (E i z'.2 : ℂ) * (ψ i z'.2 + ρψ i z')) +
            ∑ a : Fin 3, (φ a z'.2 + ρφ a z'))) z -
        cornerParent_forcing k Z ζ (theoremJ_alpha E₀ βψ βφ) (theoremJ_u H ψ) z)
      =o[𝓝 0] fun z => radius z ^ (4 : ℝ)

/-! ## 5. Norming -/

/-- **Norming**: if `Re (H_n x_n)_i ≥ δ₀²/8` eventually, `H_n → H` and
`x_n → x`, then `Re (H x)_i ≥ δ₀²/8`. The limit layer applies it with `H_n = H_L` (pair
Hessians) and `x_n = ⟨Ξ_L, p_L(0)⟩ → π_Ξ(0)`. -/
def theoremJ_norming_statement : Prop :=
  ∀ (Hn : ℕ → Fin 3 → Fin 3 → ℝ) (xn : ℕ → Fin 3 → ℂ) (H : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℂ) (i : Fin 3) (δ₀ : ℝ),
    (∀ a b, Tendsto (fun n => Hn n a b) atTop (𝓝 (H a b))) →
    (∀ b, Tendsto (fun n => xn n b) atTop (𝓝 (x b))) →
    (∀ᶠ n in atTop, δ₀ ^ 2 / 8 ≤ (∑ j : Fin 3, (Hn n i j : ℂ) * xn n j).re) →
    δ₀ ^ 2 / 8 ≤ (∑ j : Fin 3, (H i j : ℂ) * x j).re

/-! ## 6. Assembly -/

/-- The six rows of the degree-`k` source of `a_{k,Ξ}`, with the hypotheses of
`theoremJ_row1_statement` … `theoremJ_row6_statement`, and the splitting `g = f₁ + … + f₆` on
the chart ball. Row 5 pieces need not be continuous; their `y`-sphere slices are integrable. -/
structure TheoremJRows (k : ℕ) (Z ζ L : ℝ) (gΞ : Chart k → ℂ) (α u : Fin 3 → ℂ) : Prop where
  split : ∃ f₁ f₂ f₃ f₄ f₅ f₆ : Chart k → ℂ,
    (∀ z ∈ ball (0 : Chart k) L, gΞ z = f₁ z + f₂ z + f₃ z + f₄ z + f₅ z + f₆ z) ∧
    (∀ f ∈ ({f₁, f₂, f₃, f₄, f₆} : Set (Chart k → ℂ)), ContinuousOn f (ball 0 L)) ∧
    SphereSliceIntegrable f₅ L ∧
    chartPi1 f₁ =o[𝓝 0] (fun z => radius z ^ (4 : ℝ)) ∧
    chartPi1 f₂ =o[𝓝 0] (fun z => radius z ^ (4 : ℝ)) ∧
    chartPi1 f₃ =o[𝓝 0] (fun z => radius z ^ (4 : ℝ)) ∧
    chartPi1 f₄ =o[𝓝 0] (fun z => radius z ^ (4 : ℝ)) ∧
    chartPi1 f₅ =o[𝓝 0] (fun z => radius z ^ (4 : ℝ)) ∧
    (fun z => chartPi1 f₆ z - cornerParent_forcing k Z ζ α u z)
      =o[𝓝 0] (fun z => radius z ^ (4 : ℝ))

/-- **Theorem J, scalar assembly.** From Lemma A `(k; Ξ)`, the six rows and the norming, the
projected limit `a = Π₁ a_{k,Ξ}` and `ρ = Π₁ g_{k,Ξ} − forcing` satisfy
`cornerParent_theoremJ`. -/
def theoremJ_assembly_statement : Prop :=
  theoremJ_pi1_weakPoisson_statement → theoremJ_pi1_continuousOn_statement →
  theoremJ_pi1_locallyIntegrable_statement →
  ∀ (k : ℕ) (Z ζ L : ℝ) (aΞ gΞ : Chart k → ℂ) (α u : Fin 3 → ℂ) (i : Fin 3) (δ₀ : ℝ),
    0 ≤ Z → 0 < ζ →
    TheoremJLemmaAInput k Z ζ L aΞ gΞ →
    TheoremJRows k Z ζ L gΞ α u →
    δ₀ ^ 2 / 8 ≤ (u i).re →
    cornerParent_theoremJ k Z ζ L (chartPi1 aΞ)
      (fun z => chartPi1 gΞ z - cornerParent_forcing k Z ζ α u z) α u i δ₀

end ThermalCrystals.Ground
