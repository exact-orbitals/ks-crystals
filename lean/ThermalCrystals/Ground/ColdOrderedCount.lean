import ThermalCrystals.Ground.ColdLowerForm
import ThermalCrystals.Ground.ColdCountObservation
import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut

/-! # Both count gains from the same observation

The wider observation pays for the X commutator. The inner one gives
the tight measured value and the scalar loss at every required order.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin 3)

/-- A wide reading pays for both X cutoffs before any further observation.
The inner box retains its value as well as its derivative bounds. -/
theorem boxCutRows {n : ℕ}
    (X : E →L[ℝ] Column 3 H) (W : Column 3 H →L[ℝ] Column 3 H)
    (χ ξ : Cutoff n) (η : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    {p : ℕ} {U : List (Fin n) → Word → Space n × Phys → H} {C : ℝ}
    (jet : IsMixedSobolevJet p 2 U) (cap : mixedJetNormSq U p 2 ≤ C^2)
    {v : Word} (hv : v.length ≤ 2) {w : energyGraph n X}
    (wide : W.compLpL 2 volume (energyValue X w) = m1_box ξ η (U [] v)) :
    let u := energyValue X (cutEnergy X χ w)
    TopZeroHasRows p (W.compLpL 2 volume (energyValue X w)) (topZeroBoxCost ξ η |C|) ∧
      W.compLpL 2 volume u = m1_box χ η (U [] v) ∧
      TopZeroHasRows p (W.compLpL 2 volume u) (topZeroBoxCost χ η |C|) := by
  have paid (α : Cutoff n) (z : energyGraph n X)
      (read : W.compLpL 2 volume (energyValue X z) = m1_box α η (U [] v)) :
      TopZeroHasRows p (W.compLpL 2 volume (energyValue X z)) (topZeroBoxCost α η |C|) := by
    rw [read]
    exact topZero_mixed_rows_budget α η jet v hv (abs_nonneg C) (by rw [sq_abs]; exact cap)
  have narrow := m1_receiver_box_read X W χ ξ flat η w (U [] v) wide
  exact ⟨paid ξ w wide, narrow, paid χ (cutEnergy X χ w) narrow⟩

end ThermalCrystals.Ground.ColdGain
