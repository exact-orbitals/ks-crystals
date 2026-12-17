import ThermalCrystals.Ground.ColumnPeriodic
import ThermalCrystals.Ground.TorusFold

/-!
# The tagged column represents the physical density

The physical-volume normalization of `cellMeasure` and the number of sheets in the torus covering
cancel.  Thus the squared tagged-column norm agrees almost everywhere with the continuous physical
density, with no additional constant.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The squared tagged-column norm is the folded physical density, almost everywhere. -/
theorem IsDensity.column_ae {E : GroundCell M l hl} {u : Cell → ℝ} (h : E.IsDensity u) :
    ∀ᵐ x ∂cellMeasure (Λ.supercell l hl), ‖E.column x‖ ^ 2 = u (l • x) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hvol0 : ENNReal.ofReal Λ.vol ≠ 0 := by simpa using vol_pos Λ
  have hscale :
      ENNReal.ofReal ((l : ℝ) ^ 3)⁻¹ * ENNReal.ofReal (Λ.supercell l hl).vol =
        ENNReal.ofReal Λ.vol := by
    rw [supercell_volume, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hρ : Measurable fun x => ‖E.column x‖ₑ ^ 2 :=
    E.column_stronglyMeasurable.eNorm.pow_const 2
  have hv : Measurable fun θ => ENNReal.ofReal (u θ) :=
    ENNReal.measurable_ofReal.comp h.1.measurable
  have hperiod : ∀ t : Cell, l • t = 0 → ∀ g : Cell → ℝ≥0∞, Measurable g →
      (∫⁻ x, g (x + t) * ‖E.column x‖ₑ ^ 2 ∂μcell) =
        ∫⁻ x, g x * ‖E.column x‖ₑ ^ 2 ∂μcell := by
    intro t ht g hg
    apply (ENNReal.mul_right_inj
      (by simpa using vol_pos (Λ.supercell l hl)) ENNReal.ofReal_ne_top).mp
    simpa only [cellMeasure, lintegral_smul_measure, smul_eq_mul] using
      E.columnDensity_translate t ht hg
  have hmap : Measure.map (fun x : Cell => l • x)
      (μcell.withDensity fun x => ‖E.column x‖ₑ ^ 2) =
        μcell.withDensity fun θ => ENNReal.ofReal (u θ) := by
    apply Measure.ext_of_lintegral
    intro g hg
    have hq : Measurable fun x : Cell => l • x := (cellFold_preserving l hl).measurable
    rw [lintegral_map hg hq,
      lintegral_withDensity_eq_lintegral_mul _ (g := fun x => g (l • x)) hρ (hg.comp hq),
      lintegral_withDensity_eq_lintegral_mul _ (g := g) hv hg]
    simp only [Pi.mul_apply, mul_comm]
    apply (ENNReal.mul_right_inj hvol0 ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal Λ.vol * ∫⁻ x, g (l • x) * ‖E.column x‖ₑ ^ 2 ∂μcell =
          ENNReal.ofReal ((l : ℝ) ^ 3)⁻¹ *
            ∫⁻ x, g (l • x) * ‖E.column x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) := by
        rw [cellMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hscale]
      _ = ∫⁻ θ, ENNReal.ofReal (Λ.vol * u θ) * g θ ∂μcell := (h.lintegral_fold hg).symm
      _ = ENNReal.ofReal Λ.vol * ∫⁻ θ, g θ * ENNReal.ofReal (u θ) ∂μcell := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro θ
        rw [ENNReal.ofReal_mul (vol_pos Λ).le]
        ac_rfl
  have hae : (fun x => ‖E.column x‖ₑ ^ 2) =ᵐ[μcell]
      fun x => ENNReal.ofReal (u (l • x)) :=
    torus_fold_density hl hρ hv hperiod hmap
  rw [ae_cellMeasure_iff]
  filter_upwards [hae] with x hx
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg ‖E.column x‖) (h.2.1 (l • x))).mp
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hx

end GroundCell
end ThermalCrystals.Ground
