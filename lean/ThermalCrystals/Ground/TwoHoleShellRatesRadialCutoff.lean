module

public import ThermalCrystals.Ground.TwoHoleJetNorm
public import ThermalCrystals.Ground.SobolevJetRepresentative
public import ThermalCrystals.Ground.LocalSobolevJet
public import ThermalCrystals.Ground.SobolevTraceEmbedding
public import ThermalCrystals.Ground.HilbertSobolevCutoff

/-! # Shell rates: a radial chart cutoff and its plateau -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground

namespace ShellRates

variable {n : ℕ}

/-- The one-dimensional profile of the radial cutoff, as a function of `‖x‖²`. -/
def radialBump {a b : ℝ} (ha : 0 < a) (hab : a < b) : ContDiffBump (0 : ℝ) :=
  ⟨a ^ 2, b ^ 2, by positivity, by nlinarith⟩

/-- A radial smooth cutoff equal to one on `closedBall 0 a` and supported in `closedBall 0 b`. -/
def radialCutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  radialBump ha hab (‖x‖ ^ 2)

variable {a b : ℝ} (ha : 0 < a) (hab : a < b)
include ha hab

theorem radialCutoff_contDiff : ContDiff ℝ ∞ (radialCutoff (n := n) ha hab) :=
  (radialBump ha hab).contDiff.comp (contDiff_norm_sq ℝ)

theorem radialCutoff_eq_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ a) :
    radialCutoff ha hab x = 1 := by
  apply (radialBump ha hab).one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  change ‖x‖ ^ 2 ≤ a ^ 2
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem radialCutoff_eventually_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < a) :
    radialCutoff ha hab =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  have ho : IsOpen {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < a} :=
    isOpen_lt continuous_norm continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  exact radialCutoff_eq_one ha hab (le_of_lt hy)

theorem radialCutoff_eq_zero {x : EuclideanSpace ℝ (Fin n)} (hx : b ≤ ‖x‖) :
    radialCutoff ha hab x = 0 := by
  apply (radialBump ha hab).zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  change b ^ 2 ≤ ‖x‖ ^ 2
  exact pow_le_pow_left₀ (by linarith) hx 2

theorem radialCutoff_tsupport :
    tsupport (radialCutoff (n := n) ha hab) ⊆ closedBall 0 b := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  rw [mem_closedBall_zero_iff, not_le] at hn
  exact hx (radialCutoff_eq_zero ha hab hn.le)

theorem radialCutoff_hasCompactSupport : HasCompactSupport (radialCutoff (n := n) ha hab) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (radialCutoff_tsupport ha hab)

end ShellRates

end ThermalCrystals.Ground
