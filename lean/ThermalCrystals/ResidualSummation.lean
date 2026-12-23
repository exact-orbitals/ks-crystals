module

public import ThermalCrystals.Residual

/-! The `Lᵖ` norm of the square of a function in `L²ᵖ`. -/

open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals

/-- The square of a function in `L²ᵖ` is in `Lᵖ`. -/
theorem memLp_norm_squared {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    {G : Cell → V} (hG : MemLp G (2 * p) μcell) :
    MemLp (fun θ => ‖G θ‖ ^ 2) p μcell := by
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  have hn : MemLp (fun θ => ‖G θ‖) (2 * p) μcell := hG.norm
  have hh : MemLp (fun θ => ‖G θ‖ * ‖G θ‖) p μcell := hn.mul hn
  simpa only [pow_two] using hh

/-- The `Lᵖ` norm of the square is the square of the `L²ᵖ` norm. -/
theorem eLpNorm_norm_squared {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    {G : Cell → V} (hG : AEStronglyMeasurable G μcell) :
    eLpNorm (fun θ => ‖G θ‖ ^ 2) p μcell = (eLpNorm G (2 * p) μcell) ^ 2 := by
  have h := eLpNorm_norm_rpow G hG (p := p) (q := 2) (by norm_num)
  simpa only [Real.rpow_two, ENNReal.ofReal_ofNat, ENNReal.rpow_two, mul_comm] using h

end ThermalCrystals
