import ThermalCrystals.KatoLp
import ThermalCrystals.R1
import ThermalCrystals.Probes

/-!
# Quotient-residual estimates: algebra and Lebesgue-space transfer

The weighted kinetic product estimate
retains an `L^q` ground-orbital gradient; it assumes no uniform Lipschitz bound.
The quotient PDE and its uniform classical regularity estimates are separate
obligations and are not introduced as hypotheses proving the node here.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals

/-- Division by a positive density floor preserves `Lᵖ`, with the explicit norm
constant needed by the physical residual formula. -/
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
