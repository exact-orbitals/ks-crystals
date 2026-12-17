import ThermalCrystals.Ground.G1PhysicalShellLiftStatements
import ThermalCrystals.Ground.LogShellRadialNorm

/-! # Joint log-window mass directly from the lifted shell cost -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- No receiver pointwise envelope or Hilbert-valued uncurrying is
needed for the shell-to-window mass inequality. The receiver is
integrated after the radial inequality for nonnegative costs. -/
def g1_rungTwo_joint_log_cost_statement : Prop :=
  ∀ k : ℕ, ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {Y : Set Phys}, MeasurableSet Y →
    ∀ (F : ℝ × Phys → ℝ≥0∞), Measurable F → ∀ (t : ℝ), 0 < t →
    (∫⁻ y in Y, ∫⁻ s in Icc (Real.log t - Real.log 2) (Real.log t), F (s,y)) ≤
      (C * ENNReal.ofReal (t ^ (-((2*k+3 : ℕ) : ℝ)))) *
        ∫⁻ z : PartialWaveSpace k × Phys in g1ClosedShell t ×ˢ Y,
          F (Real.log ‖z.1‖,z.2)

end ThermalCrystals.Ground
