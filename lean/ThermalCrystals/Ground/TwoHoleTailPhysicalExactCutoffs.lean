import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders

/-! Retain the multiplicative plateau of the actual radial family for
the second shift. This is stronger than the size comparison alone. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalInteriorStep TransverseDomain

theorem physical_exact_cutoffs {t : ℝ} (ht : 0 < t) (top : ℕ) :
    ∃ χ : ℕ → ℝ → ℝ, ∃ c ≥ (0:ℝ), Nonempty (PhysicalRootCutoffs top t c χ) ∧
      ∀ j r, χ (j+1) r * χ j r = χ j r := by
  let h := t / (2 * ((top : ℝ) + 2))
  have hp : 0 < h := by unfold h; positivity
  let a (j : ℕ) := (2 * (j:ℝ) + 1) * h
  let b (j : ℕ) := (2 * (j:ℝ) + 2) * h
  let χ (j : ℕ) := variableRadialCut (a j) (b j)
  have ab (j : ℕ) : a j < b j := by unfold a b; linarith
  have gap (j : ℕ) : b j < a (j+1) := by unfold b a; push_cast; linarith
  have flat (j : ℕ) (r : ℝ) : χ (j+1) r * χ j r = χ j r := by
    by_cases hr : b j ≤ r
    · have eq : χ j r = 0 := variableRadialCut_outer (ab j) hr
      rw [eq, mul_zero]
    · have eq : χ (j+1) r = 1 := variableRadialCut_core (ab _) ((lt_of_not_ge hr).trans (gap j)).le
      rw [eq, one_mul]
  have pos (j : ℕ) (r : ℝ) : 0 ≤ χ j r := Real.smoothTransition.nonneg _
  have unit (j : ℕ) (r : ℝ) : χ j r ≤ 1 := Real.smoothTransition.le_one _
  have smooth (j : ℕ) : ContDiff ℝ ∞ (χ j) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  obtain ⟨c, hc, _, der⟩ := physical_root_cut_dom hp top
  refine ⟨χ, c, hc, ⟨⟨b, ?_, ?_, fun j => (radial_pad_smooth hp j).1,
    fun j => (radial_pad_smooth hp j).2, fun j _ hr => variableRadialCut_outer (ab j) hr.le,
    fun j r _ => (smooth j).differentiable (by simp) r,
    fun j => (smooth j).continuous.measurable, pos, unit, ?_, ?_, ?_⟩⟩, flat⟩
  · intro j
    unfold b
    positivity
  · intro j hj
    have le : (j:ℝ) ≤ top := by exact_mod_cast hj
    unfold b h
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0:ℝ) < 2 * ((top:ℝ)+2))]
    nlinarith
  · intro j r
    rw [abs_of_nonneg (pos j r)]
    exact (flat j r).symm.trans_le (mul_le_of_le_one_right (pos _ _) (unit j r))
  · intro j hj x i
    have e := der j hj i x
    change |cutoffPartial (fun z : Phys => χ j ‖z‖) i x| ≤ c * |χ (j+1) ‖x‖| at e
    rw [abs_of_nonneg (pos _ _)] at e
    exact e
  · intro j r hr
    apply variableRadialCut_core (ab j)
    have h₀ : 0 ≤ (j:ℝ) := j.cast_nonneg
    change r ≤ h at hr
    unfold a
    nlinarith

end ThermalCrystals.Ground.ColumnEngine
