module

public import ThermalCrystals.KatoLp
public import ThermalCrystals.Defs
public import ThermalCrystals.BasicFacts

/-! # Division by a density with a positive lower bound -/

open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals

/-- If `f` is in `Lᵖ` and `ρ ≥ m > 0`, then `f / ρ` is in `Lᵖ` with norm at most `1/m` times that
of `f`. -/
theorem memLp_div_pos_density {p : ℝ≥0∞} {f ρ : Cell → ℝ} {m : ℝ}
    (hm : 0 < m) (hρ : AEStronglyMeasurable ρ μcell)
    (hfloor : ∀ᵐ θ ∂μcell, m ≤ ρ θ) (hf : MemLp f p μcell) :
    MemLp (fun θ => f θ / ρ θ) p μcell ∧
    eLpNorm (fun θ => f θ / ρ θ) p μcell ≤
      ENNReal.ofReal (1 / m) * eLpNorm f p μcell := by
  have hmeas : AEStronglyMeasurable (fun θ => f θ / ρ θ) μcell :=
    (hf.aestronglyMeasurable.aemeasurable.div hρ.aemeasurable).aestronglyMeasurable
  have hnorm : ∀ᵐ θ ∂μcell, ‖f θ / ρ θ‖ ≤ (1 / m) * ‖f θ‖ := by
    filter_upwards [hfloor] with θ hθ
    have hpos : 0 < ρ θ := hm.trans_le hθ
    rw [norm_div, Real.norm_eq_abs (ρ θ), abs_of_pos hpos]
    have hh := div_le_div_of_nonneg_left (norm_nonneg (f θ)) hm hθ
    calc
      ‖f θ‖ / ρ θ ≤ ‖f θ‖ / m := hh
      _ = (1 / m) * ‖f θ‖ := by ring
  exact ⟨hf.of_le_mul hmeas hnorm, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hnorm p⟩

end ThermalCrystals
