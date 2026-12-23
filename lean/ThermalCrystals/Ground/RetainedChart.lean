module

public import ThermalCrystals.Ground.RetainedSequence
public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.TwoTagLiftedForms

/-! # The two-tag chart of a sequence with retained contact

`U : RetainedSequence M c` is a sequence of ground cells whose contact at a second nucleus `R` does
not tend to zero; `m = q + 1` is the lowest degree of the first tag that survives. A
`RetainedChart U` collects the following for it, on one subsequence and on one chart
`‖X‖, ‖y‖ < r`:

* the jets of the lifted modes of degree at most `m + 1`, with their form jets and sources, the
  bound of the part of degree at least `m + 2`, and the equations of the modes on the axis `X = 0`
  and on the chart;
* a test vector `Ξ` that sees the contact, its image `A Ξ` under the operator of the form, and their
  products with the derivatives of the tag potentials at the centres, all supported where these
  potentials are bounded;
* the limits of the pairings of the modes with the tests, the vanishing of the traces of degree less
  than `m`, the rates at which the limits approach their values at `X = 0`, and the regularity of
  the trace of degree `m`.

Such a chart leads to a contradiction (`retainedChart_absurd`).
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff InnerProductSpace

namespace ThermalCrystals.Ground
open Interacting Transport GroundCell

/-- A partial derivative of a tag potential at its centre: the tag (`false` for the first, `true`
for the second) and the directions. -/
abbrev TagDerivative := Bool × (Σ t : ℕ, Fin t → Fin 3)

/-- The index of a test vector: `Ξ` (`false`) or `A Ξ` (`true`), multiplied by a list of
derivatives of the tag potentials. -/
abbrev TestIndex := List TagDerivative × Bool

namespace RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (U : RetainedSequence M c)

/-- The second nucleus. -/
abbrev nucleus : Phys := crystalNucleus M U.p

/-- The lattice of the cell `j`. -/
abbrev cell (j : ℕ) : Lattice := Λ.supercell (U.seq.size j) (U.seq.size_pos j)

/-- The number of spectators of the two-tag column in the cell `j`. -/
abbrev spectatorCount (j : ℕ) : ℕ := M.q * U.seq.size j ^ 3 - 2

/-- The space of the two-tag column of the cell `j`. -/
abbrev Column (j : ℕ) := ColumnSpace' (U.cell j) (U.spectatorCount j)

/-- The potential of a tag at distance `x` from its centre, without its own pole and minus its value
at the centre, as a function of the spectators. The tag is the first for `false` and the second for
`true`. -/
def tagPotential {j : ℕ} (g : GreenLocalRepresentative (U.cell j) (U.seq.ensemble j).cell.green)
    (e : Bool) (p : TwoColumnIndex (U.spectatorCount j)) (x : Phys) : ℝ :=
  twoHoleOneTagIncrement M (U.seq.size j) (U.seq.size_pos j) g
    (reducePosition (U.cell j) (if e then U.nucleus else c)) x p.2.2.2

/-- The derivative `t` of the tag potential at the centre. -/
def tagCoefficient {j : ℕ} (g : GreenLocalRepresentative (U.cell j) (U.seq.ensemble j).cell.green)
    (t : TagDerivative) (p : TwoColumnIndex (U.spectatorCount j)) : ℝ :=
  iteratedFDeriv ℝ t.2.1 (U.tagPotential g t.1 p) 0 fun i => EuclideanSpace.single (t.2.2 i) 1

/-- The part of the chart that is fixed before the limit: cells, masks, form spaces, the jets of
the lifted modes and their equations. -/
structure ModeChart where
  /-- The cells of the subsequence. -/
  index : ℕ → ℕ
  index_mono : StrictMono index
  green (n : ℕ) :
    GreenLocalRepresentative (U.cell (index n)) (U.seq.ensemble (index n)).cell.green
  /-- The radius of the chart. -/
  r : ℝ
  r_pos : 0 < r
  /-- The common bound of all jets. -/
  C : ℝ
  C_nonneg : 0 ≤ C
  /-- The width of the holes of the form space. -/
  width : ℝ
  width_pos : 0 < width
  /-- The shift of the form. -/
  shift : ℝ
  space (n : ℕ) : (U.seq.ensemble (index n)).TagForm (U.two (index n)) (green n) c U.nucleus width
    shift
  /-- The mask `J` of the modes. -/
  mask (n : ℕ) : SmoothMultiplier.Rep (U.spectatorCount (index n))
  mode (n d : ℕ) (a : Fin (2 * d + 1)) :
    List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → U.Column (index n)
  source (n d : ℕ) (a : Fin (2 * d + 1)) :
    List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → U.Column (index n)
  form (n d : ℕ) (a : Fin (2 * d + 1)) :
    List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → (space n).Carrier
  jets : ∀ n, ∀ d ≤ U.q + 2, ∀ a, (U.seq.ensemble (index n)).LiftedModeJets (U.two (index n))
    (green n) c U.nucleus (space n) (symbolMult _ (mask n)) d a r C (mode n d a) (source n d a)
    (form n d a)
  axis_equation : ∀ n, ∀ d ≤ U.q + 2, ∀ a, (U.seq.ensemble (index n)).AxisEquation
    (U.two (index n)) (green n) c U.nucleus (space n) (symbolMult _ (mask n)) d r C (mode n d a)
    (source n d a)
  chart_equation : ∀ n, ∀ d ≤ U.q + 2, ∀ a, (U.seq.ensemble (index n)).ChartEquation
    (U.two (index n)) (green n) c U.nucleus (space n) (symbolMult _ (mask n)) d a r
  high_degree : ∀ n, (U.seq.ensemble (index n)).HighDegreeBound (U.two (index n)) c U.nucleus
    (symbolMult _ (mask n)) (U.q + 3) r C

variable {U}

namespace ModeChart

variable (P : U.ModeChart)

/-- The value of the masked mode `U_{d,a} = e^(κ_d ‖X‖ + ζ ‖y‖) a_{d,a}` at `(X, y)`. -/
def modeValue (n d : ℕ) (a : Fin (2 * d + 1)) (z : MixedSobolev.PartialWaveSpace d × Phys) :
    U.Column (P.index n) :=
  mixedPointValue (P.mode n d a) z.1 z.2

/-- The value of the masked mode in the form space. -/
def formValue (n d : ℕ) (a : Fin (2 * d + 1)) (z : MixedSobolev.PartialWaveSpace d × Phys) :
    (P.space n).Carrier :=
  mixedPointValue (P.form n d a) z.1 z.2

/-- The coefficient `b` of `∂_j` of the harmonic polynomial `∑_a Y_{m,a} U_{m,a}(0, y)`, where
`m = q + 1`. -/
def gradientValue (n : ℕ) (b : Fin (2 * U.q + 1)) (j : Fin 3) (y : Phys) : U.Column (P.index n) :=
  ∑ a, (harmonicGradCoeff U.q a b j : ℂ) • P.modeValue n (U.q + 1) a (0, y)

end ModeChart

variable (U)

/-- The two-tag chart with its tests. The traces of low degree tend to zero. -/
structure ChartWithTests extends U.ModeChart where
  /-- The configurations on which the derivatives of the tag potentials are bounded. -/
  chartSet (n : ℕ) : Set (TwoColumnIndex (U.spectatorCount (index n)))
  chartSet_exterior : ∀ n, chartSet n ⊆ twoHoleSupport (reducePosition (U.cell (index n)) c)
    (reducePosition (U.cell (index n)) U.nucleus) (width / (U.seq.size (index n) : ℝ)) _
  potential_contDiff : ∀ n, ∀ p ∈ chartSet n, ∀ e,
    ContDiffOn ℝ (U.q + 5) (U.tagPotential (green n) e p) (ball 0 r)
  potential_le : ∀ n, ∀ p ∈ chartSet n, ∀ e, ∀ k ≤ U.q + 5, ∀ x ∈ ball (0 : Phys) r,
    ‖iteratedFDeriv ℝ k (U.tagPotential (green n) e p) x‖ ≤ C
  /-- The test vectors. -/
  test (n : ℕ) (τ : TestIndex) : (space n).Carrier
  test_bound : ∀ τ, ∃ B, ∀ n, ‖test n τ‖ ≤ B
  test_mem_chartSet : ∀ n τ, ∀ᵐ p ∂twoTagColumnMeasure (U.cell (index n)) _,
    (space n).evaluation (test n τ) p ≠ 0 → p ∈ chartSet n
  test_mask : ∀ n τ, symbolMult _ (mask n) ((space n).evaluation (test n τ)) =
    (space n).evaluation (test n τ)
  /-- Multiplication by a derivative of a tag potential of order `1` to `q + 4`. -/
  test_cons : ∀ n (t : TagDerivative) w e, 1 ≤ t.2.1 → t.2.1 ≤ U.q + 4 →
    (space n).evaluation (test n (t :: w, e)) =ᵐ[twoTagColumnMeasure (U.cell (index n)) _]
      fun p => (U.tagCoefficient (green n) t p : ℂ) * (space n).evaluation (test n (w, e)) p
  /-- The second test is the image of the first under the operator of the form. -/
  test_image : ∀ n θ, inner ℂ (test n ([], false)) θ =
    inner ℂ ((space n).evaluation (test n ([], true))) ((space n).evaluation θ)
  /-- The component of the norming vector. -/
  component : Fin (2 * U.q + 1)
  direction : Fin 3
  lowerBound : ℝ
  lowerBound_pos : 0 < lowerBound
  norming : ∀ n, lowerBound ≤ (inner ℂ ((space n).evaluation (test n ([], false)))
    (∑ j, ((U.seq.ensemble (index n)).twoHolePairHessian (green n) c U.nucleus direction j : ℂ) •
      toModeChart.gradientValue n component j 0)).re
  /-- The traces of degree less than `m` tend to zero. -/
  trace_tendsto : ∀ d ≤ U.q, ∀ a, TendstoUniformlyOn
    (fun n y => ‖toModeChart.modeValue n d a (0, y)‖) 0 atTop (ball 0 r)

/-- The two-tag chart with its tests and the limits of the pairings. -/
structure RetainedChart extends U.ChartWithTests where
  /-- The limit of the pairing of the mode with a test. -/
  value (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) : MixedSobolev.PartialWaveSpace d × Phys → ℂ
  /-- The limit of the pairing of the mode with a test in the form space. -/
  energy (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) : MixedSobolev.PartialWaveSpace d × Phys → ℂ
  value_continuous : ∀ d ≤ U.q + 2, ∀ a τ, Continuous (value d a τ)
  energy_continuous : ∀ d ≤ U.q + 2, ∀ a τ, Continuous (energy d a τ)
  value_tendsto : ∀ d ≤ U.q + 2, ∀ a τ, TendstoLocallyUniformly
    (fun n z => inner ℂ ((space n).evaluation (test n τ)) (toModeChart.modeValue n d a z))
    (value d a τ) atTop
  energy_tendsto : ∀ d ≤ U.q + 2, ∀ a τ, TendstoLocallyUniformly
    (fun n z => inner ℂ (test n τ) (toModeChart.formValue n d a z)) (energy d a τ) atTop
  energy_axis : ∀ d ≤ U.q, ∀ a τ, ∀ y ∈ ball (0 : Phys) r, energy d a τ (0, y) = 0
  /-- Near `X = 0` the limits of the modes differ from their traces by `O(‖X‖²)` in the Hölder norm
  of exponent `1 / 2` in `y`. -/
  value_rate : ∀ d ≤ U.q + 2, ∀ a τ, ∃ B, ∀ X y y',
    ‖value d a τ (X, y) - value d a τ (0, y)‖ ≤ B * ‖X‖ ^ 2 ∧
    ‖(value d a τ (X, y) - value d a τ (0, y)) - (value d a τ (X, y') - value d a τ (0, y'))‖ ≤
      B * ‖X‖ ^ 2 * ‖y - y'‖ ^ (1 / 2 : ℝ)
  /-- The limits in the form space differ from their traces by `o(‖X‖ ^ (3 / 2))` in the same
  norm. -/
  energy_rate : ∀ d ≤ U.q + 2, ∀ a τ, ∀ ε > (0 : ℝ), ∀ᶠ X in 𝓝 (0 : MixedSobolev.PartialWaveSpace d), ∀ y y',
    ‖energy d a τ (X, y) - energy d a τ (0, y)‖ ≤ ε * ‖X‖ ^ (3 / 2 : ℝ) ∧
    ‖(energy d a τ (X, y) - energy d a τ (0, y)) - (energy d a τ (X, y') - energy d a τ (0, y'))‖ ≤
      ε * ‖X‖ ^ (3 / 2 : ℝ) * ‖y - y'‖ ^ (1 / 2 : ℝ)
  /-- The trace of degree `m` is continuously differentiable in the gauge `e^(ζ ‖y‖)`. -/
  trace_contDiff : ∀ a τ, ContDiffOn ℝ 1 (fun y => value (U.q + 1) a τ (0, y)) (ball 0 r)
  /-- The Coulomb operator maps the trace of degree `m` to a continuous function. -/
  trace_equation : ∀ a τ, ∃ h : Phys → ℂ, ContinuousOn h (ball 0 r) ∧
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      ∫ y, (-(1 / 2 : ℝ) * coordinateLaplacian φ y -
          centreCharge M U.nucleus / ‖y‖ * φ y) •
        (Real.exp (-centreCharge M U.nucleus * ‖y‖) • value (U.q + 1) a τ (0, y)) =
      ∫ y, φ y • h y

end RetainedSequence

end ThermalCrystals.Ground
