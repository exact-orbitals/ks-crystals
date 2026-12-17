import ThermalCrystals.GroundMajorant
import ThermalCrystals.WeakDensityFloor

/-! The Lᵖ majorant of the actual Γ ground equation. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer

theorem groundMajorant_norm {v : Cell → ℝ} {t P B e : ℝ} (ht : 1 ≤ t)
    (hP : 0 ≤ P) (hB : |e| ≤ B)
    (hv : MemLp (fun x => max (v x) 0) (ENNReal.ofReal t) μcell)
    (h : eLpNorm (fun x => max (v x) 0) (ENNReal.ofReal t) μcell ≤ ENNReal.ofReal P) :
    MemLp (groundMajorant v e) (ENNReal.ofReal t) μcell ∧
      eLpNorm (groundMajorant v e) (ENNReal.ofReal t) μcell ≤ ENNReal.ofReal (2*(P+B)) := by
  let f := fun x => max (v x) 0
  let d := fun _ : Cell => |e|
  have ht' : 1 ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.mpr ht
  have hd : MemLp d (ENNReal.ofReal t) μcell := memLp_const _
  have hd' : eLpNorm d (ENNReal.ofReal t) μcell ≤ ENNReal.ofReal B := by
    dsimp only [d]
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one ht)).ne'
      (IsProbabilityMeasure.ne_zero μcell),measure_univ,ENNReal.one_rpow,mul_one,
      Real.eNorm_eq_ofReal_abs,abs_abs]
    exact ENNReal.ofReal_le_ofReal hB
  have hsum := (eLpNorm_add_le (f := f) (g := d) ht').trans
    (add_le_add h hd')
  have H : eLpNorm (groundMajorant v e) (ENNReal.ofReal t) μcell ≤ ENNReal.ofReal (2*(P+B)) := by
    change eLpNorm ((2 : ℝ) • (f+d)) (ENNReal.ofReal t) μcell ≤ _
    rw [eLpNorm_const_smul,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_add hP ((abs_nonneg e).trans hB)]
    simpa only [Real.eNorm_eq_ofReal_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] using
      mul_le_mul_right hsum (‖(2:ℝ)‖ₑ)
  exact ⟨(hv.add hd).const_smul (2 : ℝ),H⟩

end ThermalCrystals.GridMinimizer
