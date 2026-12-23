module

public import ThermalCrystals.Ground.RetainedLimitEquation

/-! # The first-tag source in the limit

`P.FirstTagLimit d a τ K` collects what the limit equation of the mode `(d, a)` and the test `τ`
needs from the source of the first tag: up to an error of order five the source is a bounded
sequence that converges to a sum of lower modes with smooth coefficients, the leading term with the
function `K`, and an error of order four whose odd part is of smaller order. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport AxisBootstrap

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- The gauge of the mode of degree `e` at the radius `r`. -/
def gauge (_ : U.RetainedChart) (e : ℕ) (r : ℝ) (y : Phys) : ℝ :=
  Real.exp (-(twoHoleKappa (centreCharge M c) e * r + centreCharge M U.nucleus * ‖y‖))

/-- The test vector of the chart as a column. -/
def testColumn (n : ℕ) (τ : TestIndex) : U.Column (P.index n) :=
  (P.space n).evaluation (P.test n τ)

theorem testColumn_bound (τ : TestIndex) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖P.testColumn n τ‖ ≤ B := by
  obtain ⟨B, bound⟩ := P.test_bound τ
  refine ⟨B, (norm_nonneg _).trans (bound 0), fun n => ?_⟩
  calc _ ≤ ‖(P.space n).evaluation‖ * ‖P.test n τ‖ := (P.space n).evaluation.le_opNorm _
    _ ≤ 1 * ‖P.test n τ‖ := mul_le_mul_of_nonneg_right (P.space n).contractive (norm_nonneg _)
    _ ≤ B := by rw [one_mul]; exact bound n

/-- The source of the first tag in the equation of the mode `(d, a)`, paired with the test `τ` and
without its gauge. -/
def firstTagSource (n d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (z : Chart d) : ℂ :=
  P.gauge d ‖z.1‖ z.2 • inner ℂ (P.testColumn n τ)
    ((U.seq.ensemble (P.index n)).twoHoleLiftedSource (U.two (P.index n)) (P.green n) c U.nucleus
      (centreCharge M c) (centreCharge M U.nucleus) P.width d a z)

/-- The limit of the source of the first tag. -/
def FirstTagLimit (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (K : Phys → ℂ) : Prop :=
  ∃ T > (0 : ℝ), ∃ (I : Type) (_ : Fintype I) (e : I → ℕ) (b : ∀ i, Fin (2 * e i + 1))
    (σ : I → TestIndex) (C : I → Phys → ℂ) (R : Chart d → ℂ) (B : ℝ) (g : ℕ → Chart d → ℂ),
    (∀ i, e i ≤ U.q) ∧ (∀ i, ContDiffOn ℝ 1 (C i) (ball 0 T)) ∧ ContinuousOn K (ball 0 T) ∧
    ContinuousOn R (ball 0 T) ∧ (∀ z ∈ ball (0 : Chart d) T, ‖R z‖ ≤ B * radius z ^ (4 : ℝ)) ∧
    (∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ z ∈ ball (0 : Chart d) r,
      ‖R z - R (z.1, -z.2)‖ ≤ δ * radius z ^ (4 : ℝ)) ∧
    (∀ᶠ n in atTop,
      AEStronglyMeasurable (P.firstTagSource n d a τ) (volume.restrict (ball 0 T)) ∧
      AEStronglyMeasurable (g n) (volume.restrict (ball 0 T)) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T), ‖g n z‖ ≤ B ∧
        ‖P.firstTagSource n d a τ z - g n z‖ ≤ B * radius z ^ 5) ∧
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T), Tendsto (fun n => g n z) atTop
      (𝓝 (∑ i, C i z.2 * P.radialMode (e i) (b i) (σ i) ‖z.1‖ z.2 + R z +
        couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1)) K z))

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
