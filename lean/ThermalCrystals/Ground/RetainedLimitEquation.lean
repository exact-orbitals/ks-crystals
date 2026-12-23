module

public import ThermalCrystals.Ground.RetainedOddEquation

/-! # The limit equations of the lower modes

Let `u` be the limit of the pairing of the mode `(d, a)` with the test `τ`, without its exponential
factors, and `λ` the limit of its pairing in the form space. `P.LimitEquation d a τ K` says that
near the origin `(-½ Δ - Z / ‖X‖ - ζ / ‖y‖) u` is `-λ`, plus a sum of lower modes with smooth
coefficients in `y`, plus the leading term, which is `-‖X‖² e^(-κ ‖X‖) K(y) / (2q + 3)`, plus an
error `R`. The error is of order four, and its odd part in `y` is of smaller order.
`P.LimitEquations` collects these equations for all degrees at most `q` and says that for the
norming component and the test `Ξ` the function `K` is the coupling `P.coupling`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport AxisBootstrap

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- The limit of a lower mode without its gauges, as a function of `‖X‖ = r` and `y`. -/
def radialMode (e : ℕ) (b : Fin (2 * e + 1)) (σ : TestIndex) (r : ℝ) (y : Phys) : ℂ :=
  U.lowerPart e false (P.value e b σ) (EuclideanSpace.single 0 r, y)

/-- The limit equation of one mode and one test. -/
def LimitEquation (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (K : Phys → ℂ) : Prop :=
  ∃ T > (0 : ℝ), ∃ (I : Type) (_ : Fintype I) (e : I → ℕ) (b : ∀ i, Fin (2 * e i + 1))
    (σ : I → TestIndex) (C : I → Phys → ℂ) (R : Chart d → ℂ) (B : ℝ),
    (∀ i, e i ≤ U.q) ∧ (∀ i, ContDiffOn ℝ 1 (C i) (ball 0 T)) ∧ ContinuousOn K (ball 0 T) ∧
    IntegrableOn R (ball 0 T) ∧
    (∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T), ‖R z‖ ≤ B * radius z ^ (4 : ℝ)) ∧
    (∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) r),
      ‖R z - R (z.1, -z.2)‖ ≤ δ * radius z ^ (4 : ℝ)) ∧
    WeakPoissonOn (ball 0 T) (U.lowerPart d false (P.value d a τ))
      (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
        (U.lowerPart d false (P.value d a τ))
        (fun z => -U.lowerPart d false (P.energy d a τ) z +
          ∑ i, C i z.2 * P.radialMode (e i) (b i) (σ i) ‖z.1‖ z.2 + R z)
        (couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1)) K))

/-- The limit equations for all degrees at most `q`, with the coupling in the leading term
for the norming component of degree `q` and the test `Ξ`. -/
def LimitEquations : Prop :=
  (∀ d ≤ U.q, ∀ (a : Fin (2 * d + 1)) (τ : TestIndex), ∃ K, P.LimitEquation d a τ K) ∧
    P.LimitEquation U.q P.component ([], false) P.coupling

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
