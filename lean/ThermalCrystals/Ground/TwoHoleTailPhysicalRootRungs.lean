import ThermalCrystals.Ground.TwoHoleTailPhysicalWiderBase
import ThermalCrystals.Ground.TwoHoleTailPadFamilies

/-! Common physical scales for the fixed tower and all the wider x-pads. -/

noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ConormalInteriorStep

abbrev rootRadialCut (h₀ : ℝ) (j : ℕ) (y : Phys) :=
  variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y‖

theorem physical_radial_root_support {h₀ b : ℝ} (hh₀ : 0 < h₀) {top : ℕ}
    (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) (j : ℕ) (hj : j ≤ top) :
    tsupport (rootRadialCut h₀ j) ⊆ closedBall (0:Phys) (b/4) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have idx : (j:ℝ) ≤ (top:ℝ) := by exact_mod_cast hj
  have sub : (2*(j:ℝ)+2)*h₀ ≤ b/4 :=
    (mul_le_mul_of_nonneg_right (by linarith : 2*(j:ℝ)+2 ≤ 2*(top:ℝ)+2) hh₀.le).trans room
  apply mem_closedBall_zero_iff.mpr
  by_contra! large
  exact hy (variableRadialCut_outer (by nlinarith : (2*(j:ℝ)+1)*h₀ < (2*(j:ℝ)+2)*h₀)
    (sub.trans large.le))

private theorem abs_mul_fixed_le {a b A : ℝ} (h : |a| ≤ A) (eq : a * b = a) :
    |a| ≤ A * |b| :=
  calc
    |a| = |a| * |b| := by rw [← abs_mul, eq]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- At zero shift, the same radial margin gives both cutoff inequalities
for the native action, with one constant selected before the cell. -/
theorem physical_root_cut_dom {h₀ : ℝ} (hh₀ : 0 < h₀) (top : ℕ) :
    ∃ A ≥ (0:ℝ),
      (∀ j ≤ top, ∀ y, |rootRadialCut h₀ j y| ≤ A * |rootRadialCut h₀ (j+1) y|) ∧
      ∀ j ≤ top, ∀ i y, |cutoffPartial (rootRadialCut h₀ j) i y| ≤ A * |rootRadialCut h₀ (j+1) y| := by
  have bounds (j : ℕ) := shift_sup_bounds (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
  choose C hC D hD both using bounds
  obtain ⟨A, hA, upper⟩ := exists_uniform_pad_bound (fun j => max (C j) (D j))
    (fun j => (hC j).trans (le_max_left _ _)) top
  have flat (j : ℕ) := radial_pad_shift_margin hh₀ j 0 (by simpa using hh₀)
  refine ⟨A, hA, ?_, ?_⟩
  · intro j hj y
    apply abs_mul_fixed_le
    · have le := ((both j 0).1 y).trans ((le_max_left _ _).trans (upper j hj))
      simpa only [rootRadialCut, sub_zero] using le
    · simpa only [rootRadialCut, sub_zero] using (flat j).1 y
  · intro j hj i y
    apply abs_mul_fixed_le
    · have le := ((both j 0).2 y i).trans ((le_max_right _ _).trans (upper j hj))
      simpa only [rootRadialCut, sub_zero] using le
    · simpa only [rootRadialCut, sub_zero] using (flat j).2.2 y i

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

/-- This choice works for the eightfold common core as well as for
the original smooth gate, at all rungs down to the finest one. -/
theorem physical_root_width {δg : ℝ} (hδg : 0 < δg) (top : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    let δ := ((8*δg)/(2:ℝ)^top)/16
    let width := δ / (l:ℝ)
    0 < δ ∧ 0 < width ∧ ∀ j ≤ top,
      4 * width ≤ 2 * ((8*δg)/(2:ℝ)^j/(l:ℝ)) ∧
      4 * (2*(2*(2*width))) ≤ 2 * ((8*δg)/(2:ℝ)^j/(l:ℝ)) := by
  intro δ width
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr (show 0 < l from hl)
  have hpδ : 0 < δ := by unfold δ; positivity
  have hw := div_pos hpδ hp
  have eq : 4 * (2*(2*(2*width))) = 2 * ((8*δg)/(2:ℝ)^top/(l:ℝ)) := by
    dsimp [width, δ]
    ring
  refine ⟨hpδ, hw, ?_⟩
  intro j hj
  have wide := physical_root_rung_plateau hδg hj eq.le
  exact ⟨(by change 0 < width at hw; linarith), wide⟩

end ThermalCrystals.Ground.GroundCell
