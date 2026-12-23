module

public import ThermalCrystals.Ground.LeadingTrace
public import ThermalCrystals.Ground.TestedChart

/-! # The two-tag chart in the limit

A `TestedChart` gives a `RetainedChart`: on a subsequence the pairings of the modes with the tests
converge. The limits differ from their values at `X = 0` by `O(‖X‖²)` in the column space and by
`o(‖X‖ ^ (3 / 2))` in the form space, the traces of low degree vanish also in the form space, and
the leading trace solves the Coulomb equation. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.RetainedSequence
open Interacting Transport GroundCell

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}

/-- The modes on a subsequence. -/
def ModeChart.restrict (P : U.ModeChart) {φ : ℕ → ℕ} (mono : StrictMono φ) : U.ModeChart where
  index := P.index ∘ φ
  index_mono := P.index_mono.comp mono
  green n := P.green (φ n)
  r := P.r
  r_pos := P.r_pos
  C := P.C
  C_nonneg := P.C_nonneg
  width := P.width
  width_pos := P.width_pos
  shift := P.shift
  space n := P.space (φ n)
  mask n := P.mask (φ n)
  mode n := P.mode (φ n)
  source n := P.source (φ n)
  form n := P.form (φ n)
  jets n := P.jets (φ n)
  axis_equation n := P.axis_equation (φ n)
  chart_equation n := P.chart_equation (φ n)
  high_degree n := P.high_degree (φ n)

namespace TestedChart

variable (P : U.TestedChart)

theorem evaluation_test_le {τ : TestIndex} {B : ℝ} (hB : ∀ n, ‖P.test n τ‖ ≤ B) (n : ℕ) :
    ‖(P.space n).evaluation (P.test n τ)‖ ≤ B :=
  ((P.space n).evaluation.le_of_opNorm_le (P.space n).contractive _).trans
    ((one_mul _).le.trans (hB n))

/-- Near `X = 0` the limits in the column space differ from their traces by `O(‖X‖²)`, also in the
Hölder norm of exponent `1 / 2` in `y`. -/
theorem value_rate {φ : ℕ → ℕ} {d : ℕ} (hd : d ≤ U.q + 2) (a : Fin (2 * d + 1)) (τ : TestIndex)
    {f : MixedSobolev.PartialWaveSpace d × Phys → ℂ} (limit : ∀ z, Tendsto (fun n =>
      inner ℂ ((P.space (φ n)).evaluation (P.test (φ n) τ)) (P.modeValue (φ n) d a z)) atTop
        (𝓝 (f z))) : ∃ B, ∀ X y y', ‖f (X, y) - f (0, y)‖ ≤ B * ‖X‖ ^ 2 ∧
      ‖(f (X, y) - f (0, y)) - (f (X, y') - f (0, y'))‖ ≤
        B * ‖X‖ ^ 2 * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB⟩ := P.test_bound τ
  exact exists_limit_rate P.C_nonneg (fun n => (P.jets (φ n) d hd a).mode_jet)
    (fun n => (P.jets (φ n) d hd a).mode_bound) (fun n => (P.jets (φ n) d hd a).mode_even)
    (fun n => P.evaluation_test_le hB (φ n)) limit

/-- The limits of the pairings of low degree in the form space vanish at `X = 0`. -/
theorem energy_axis {φ : ℕ → ℕ} (mono : StrictMono φ) {d : ℕ} (hd : d ≤ U.q)
    (a : Fin (2 * d + 1)) (τ : TestIndex) {f : MixedSobolev.PartialWaveSpace d × Phys → ℂ} (cont : Continuous f)
    (limit : TendstoLocallyUniformly (fun n z =>
      inner ℂ (P.test (φ n) τ) (P.formValue (φ n) d a z)) f atTop) :
    ∀ y ∈ ball (0 : Phys) P.r, f (0, y) = 0 :=
  axis_limit_eq_zero (fun n => (P.jets (φ n) d (by omega) a).form_jet) (fun n => P.test (φ n) τ)
    cont limit fun ψ hψ cψ supp =>
      (P.average_tendsto d hd a τ ψ hψ cψ supp).comp mono.tendsto_atTop

/-- The limit of the traces is continuously differentiable after multiplication by `e^(ζ ‖y‖)`, and
the Coulomb operator maps it to a continuous function. -/
theorem trace_regular {φ : ℕ → ℕ} {d : ℕ} (hd : d ≤ U.q + 2) (a : Fin (2 * d + 1)) (τ : TestIndex)
    {f : Phys → ℂ} (limit : ∀ y ∈ ball (0 : Phys) P.r, Tendsto (fun n =>
      inner ℂ ((P.space (φ n)).evaluation (P.test (φ n) τ)) (P.modeValue (φ n) d a (0, y))) atTop
        (𝓝 (f y))) :
    ContDiffOn ℝ 1 f (ball 0 P.r) ∧ ∃ h : Phys → ℂ, ContinuousOn h (ball 0 P.r) ∧
      ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 P.r →
        ∫ y, (-(1 / 2 : ℝ) * coordinateLaplacian ψ y - centreCharge M U.nucleus / ‖y‖ * ψ y) •
          (Real.exp (-centreCharge M U.nucleus * ‖y‖) • f y) = ∫ y, ψ y • h y := by
  obtain ⟨B, hB⟩ := P.test_bound τ
  obtain ⟨W, hW, potential⟩ := P.test_potential
  choose w holder read using fun n => potential (φ n) τ
  have J (n : ℕ) := P.jets (φ n) d hd a
  exact leading_trace (fun n => (P.space (φ n)).contractive) P.r_pos P.C_nonneg hW
    (fun n => (J n).mode_jet) (fun n => (J n).mode_bound) (fun n => (J n).mode_jet_three)
    (fun n => (J n).mode_bound_three) (fun n => (J n).source_jet) (fun n => (J n).source_bound)
    (fun n => (J n).form_jet) (fun n => (J n).form_bound) (fun n => (J n).evaluation_pointValue 0)
    (fun n => hB (φ n)) holder read (fun n ψ hψ cψ supp => (P.axis_equation (φ n) d hd a).2
      (P.test (φ n) τ) (P.test_mask (φ n) τ) 0 (mem_ball_self P.r_pos) ψ hψ cψ supp) limit

end TestedChart

/-- **The two-tag chart in the limit.** -/
theorem TestedChart.exists_retainedChart (P : U.TestedChart) : Nonempty U.RetainedChart := by
  obtain ⟨φ, mono, f, hf⟩ := P.exists_limits
  have point {d : ℕ} (hd : d ≤ U.q + 2) (a τ) (z) :=
    (tendstoLocallyUniformlyOn_univ.2 (hf d hd a τ).2.1).tendsto_at (mem_univ z)
  exact ⟨{
    toModeChart := P.toModeChart.restrict mono
    chartSet := fun n => P.chartSet (φ n)
    chartSet_exterior := fun n => P.chartSet_exterior (φ n)
    potential_contDiff := fun n => P.potential_contDiff (φ n)
    potential_le := fun n => P.potential_le (φ n)
    test := fun n => P.test (φ n)
    test_bound := fun τ => (P.test_bound τ).imp fun B h n => h (φ n)
    test_mem_chartSet := fun n => P.test_mem_chartSet (φ n)
    test_mask := fun n => P.test_mask (φ n)
    test_cons := fun n => P.test_cons (φ n)
    test_image := fun n => P.test_image (φ n)
    component := P.component
    direction := P.direction
    lowerBound := P.lowerBound
    lowerBound_pos := P.lowerBound_pos
    norming := fun n => P.norming (φ n)
    value := fun d a τ => f d a τ false
    energy := fun d a τ => f d a τ true
    value_continuous := fun d hd a τ => (hf d hd a τ).1 false
    energy_continuous := fun d hd a τ => (hf d hd a τ).1 true
    value_tendsto := fun d hd a τ => (hf d hd a τ).2.1
    energy_tendsto := fun d hd a τ => (hf d hd a τ).2.2.1
    trace_tendsto := fun d hd a => fun u hu =>
      mono.tendsto_atTop.eventually (P.trace_tendsto d hd a u hu)
    energy_axis := fun d hd a τ => P.energy_axis mono hd a τ ((hf d (by omega) a τ).1 true)
      (hf d (by omega) a τ).2.2.1
    value_rate := fun d hd a τ => P.value_rate hd a τ (point hd a τ)
    energy_rate := fun d hd a τ => (hf d hd a τ).2.2.2
    trace_contDiff := fun a τ => (P.trace_regular (by omega) a τ fun y _ =>
      point (by omega) a τ (0, y)).1
    trace_equation := fun a τ => (P.trace_regular (by omega) a τ fun y _ =>
      point (by omega) a τ (0, y)).2 }⟩

end ThermalCrystals.Ground.RetainedSequence
