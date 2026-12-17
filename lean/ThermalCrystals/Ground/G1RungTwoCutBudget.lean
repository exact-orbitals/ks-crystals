import ThermalCrystals.Ground.G1RungTwoReceiverCutCost
import ThermalCrystals.Ground.TwoHoleShellRatesChartCutoff

/-! # A uniform pre-cell budget on the two signed local towers -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- This is just the normalized measured shell estimate. Use it separately
for the signed upper projection and the sum of the signed lower rows. -/
def G1LocalShellCost {K : Type} [NormedAddCommGroup K]
    (k : ℕ) (R ε₀ A : ℝ) (Y : Set Phys) (V : ℕ → List (Fin 3) → ℝ → Phys → K) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 2*R → ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 →
    let S := (g1ClosedShell t : Set (PartialWaveSpace k)) ×ˢ Y
    let F := fun z : PartialWaveSpace k × Phys => V j v (Real.log ‖z.1‖) z.2
    MemLp F 2 (volume.restrict S) ∧
      t ^ (-(2*(k:ℝ)+3)) * (∫ z in S, ‖F z‖^2) ≤ (A*t^(-ε₀))^2

def g1ReceiverCut {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (χ : Phys → ℝ) (Y : Set Phys) (V : ℕ → List (Fin 3) → ℝ → Phys → K)
    (j : ℕ) (w : List (Fin 3)) (x : ℝ) (y : Phys) : K :=
  chartCutoffJet χ (fun v => Y.indicator (V j v x)) w y

end ThermalCrystals.Ground
