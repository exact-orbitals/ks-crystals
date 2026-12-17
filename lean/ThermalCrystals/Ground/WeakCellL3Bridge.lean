import ThermalCrystals.Ground.ZeroTemperatureAssembly
import ThermalCrystals.BoundaryPeriodicGreen

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace ThermalCrystals.Ground

/-- Physical-volume weak cubic integrability implies the Haar-probability version. -/
theorem weakCellL3_of_physical {Λ : Lattice} {v : Cell → ℝ}
    (h : PhysicalBoundary.WeakCellL3 Λ v) : WeakCellL3 v := by
  obtain ⟨hv, C, hC⟩ := h
  have vol0 : ENNReal.ofReal Λ.vol ≠ 0 := by simpa using vol_pos Λ
  have ac : μcell ≪ cellMeasure Λ := Measure.absolutelyContinuous_smul vol0
  refine ⟨hv.mono_ac ac, ENNReal.ofReal (8 * C / Λ.vol), ENNReal.ofReal_lt_top, ?_⟩
  intro t ht
  let S := {x | t ≤ ‖v x‖}
  let T := {x | t / 2 < |v x|}
  have hST : S ⊆ T := by
    intro x hx
    change t ≤ ‖v x‖ at hx
    change t / 2 < |v x|
    rw [← Real.norm_eq_abs]
    linarith
  have hm : μcell.real S ≤ μcell.real T := measureReal_mono hST
  have hCT := hC (t / 2) (by positivity)
  change (t / 2) ^ 3 * (cellMeasure Λ).real T ≤ C at hCT
  rw [cellMeasure, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (vol_pos Λ).le] at hCT
  have hreal : t ^ 3 * μcell.real S ≤ 8 * C / Λ.vol := by
    rw [le_div_iff₀ (vol_pos Λ)]
    nlinarith [mul_le_mul_of_nonneg_left hm
      (mul_nonneg (pow_nonneg ht.le 3) (vol_pos Λ).le)]
  rw [← ofReal_measureReal (measure_ne_top μcell S),
    ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (pow_nonneg ht.le 3)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The nuclear potential has the ground weak cubic endpoint but not strong cubic integrability. -/
theorem nuclear_ground_weak_not_strong {Λ : Lattice} (M : NeutralMotif Λ)
    {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    WeakCellL3 (PhysicalBoundary.nuclear Λ M G) ∧
      ¬ MemLp (PhysicalBoundary.nuclear Λ M G) 3 μcell := by
  have h := PhysicalBoundary.nuclear_weak_not_strong_cubic M hG
  exact ⟨weakCellL3_of_physical h.1, h.2⟩

end ThermalCrystals.Ground

