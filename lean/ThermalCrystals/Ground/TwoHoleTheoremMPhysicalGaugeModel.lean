import ThermalCrystals.Ground.PhysicalLiftedCuspTrace
import ThermalCrystals.Ground.TwoHoleTheoremMCuspReduction

/-! # Theorem M: the physical first-cusp test multiplier -/

noncomputable section

open Set
namespace ThermalCrystals.Ground
open ColumnEngine LiftRegularity

/-- The existing physical cusp tests realize the two smooth multipliers
needed for the actual first-tag conjugation on a punctured receiver test. -/
theorem twoHoleTheoremM_physical_gauge_model (d : ℕ) (Z : ℝ)
    {ψ : PartialWaveSpace d → ℝ} (away : (0 : PartialWaveSpace d) ∉ tsupport ψ) :
    Nonempty (TwoHoleTheoremMGaugeModel d (Z / ((d : ℝ) + 1)) Z ψ) := by
  let κ := Z / ((d : ℝ) + 1)
  obtain ⟨s, hs, hsh⟩ := cusp_test_multiplier κ away
  obtain ⟨t, ht, hth⟩ := cusp_test_multiplier (-κ) away
  have coord (X : PartialWaveSpace d) (i : Fin (2 * d + 3)) :
      cuspDirection i X = unitRadialDrift d X i := by
    simp [cuspDirection, unitRadialDrift, div_eq_mul_inv, mul_comm]
  have hz : κ * ((↑(2 * d + 3) : ℝ) - 1) = 2 * Z := by
    dsimp [κ]
    push_cast
    field_simp
    ring
  refine ⟨⟨s, t, hs, ht, fun X h => (hsh X h).1, fun X h => (hth X h).1, ?_, ?_, ?_⟩⟩
  · intro X hx i
    have h := (hsh X hx).2.1 i
    change twoHoleTheoremM_part i s X = (κ * cuspDirection i X) * cuspGauge κ X at h
    rw [coord, ← (hsh X hx).1] at h
    exact h
  · intro X hx i
    have h := (hth X hx).2.1 i
    change twoHoleTheoremM_part i t X = (-κ * cuspDirection i X) * cuspGauge (-κ) X at h
    rw [coord, ← (hth X hx).1] at h
    exact h
  · intro X hx
    have h := (hsh X hx).2.2
    change twoHoleTheoremM_delta s X = (κ ^ 2 + κ * ((↑(2 * d + 3) : ℝ) - 1) / ‖X‖) *
      cuspGauge κ X at h
    rw [hz, ← (hsh X hx).1] at h
    exact h

end ThermalCrystals.Ground
