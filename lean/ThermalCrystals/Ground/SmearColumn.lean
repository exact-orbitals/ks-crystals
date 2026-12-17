import ThermalCrystals.Ground.SmearMoment
import ThermalCrystals.Ground.TheoremJBSourceColumn
import ThermalCrystals.Ground.TheoremJSecondTraceMask

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell
open Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "Col" => ColumnSpace' S (M.q * l ^ 3 - 2)

/-- The outer mask absorbs the inner mask before applying the patch moments. -/
theorem smear_column_moment (hn : 2 ≤ M.q * l ^ 3) (c R : Phys) {δ h : ℝ}
    (hδ : 0 < δ) (hfit : ‖toCoordCLM S‖ * h < 1 / 2) (V W : Col →L[ℂ] Col)
    {K : Phys × Phys → ℝ} (hK : MemLp K 2 (volume.restrict (ball (0 : Phys × Phys) h)))
    {C : ℝ} (hC : 0 ≤ C)
    (count : (∫⁻ z in ball (0 : Phys) h ×ˢ ball (0 : Phys) h,
      ‖V (E.twoHolePhysicalSmoothMask c R (32*δ) (E.twoHoleChartColumn hn c R z))‖ₑ ^ 2)
        ≤ ENNReal.ofReal C)
    (field : (∫⁻ z in ball (0 : Phys) h ×ˢ ball (0 : Phys) h,
      ‖W (E.twoHolePhysicalSmoothMask c R (32*δ) (E.twoHoleChartColumn hn c R z))‖ₑ ^ 2)
        ≤ ENNReal.ofReal C) :
    ‖(V + W) (E.twoHolePhysicalSmoothMask c R (32*δ)
      (∫ z in ball (0 : Phys × Phys) h, K z • E.twoHolePhysicalSmoothMask c R δ
        (E.twoHoleChartColumn hn c R z)))‖ ≤
      2 * Real.sqrt C * Real.sqrt (∫ z in ball (0 : Phys × Phys) h, ‖K z‖ ^ 2) := by
  have col : MemLp (E.twoHoleChartColumn hn c R) 2
      (volume.restrict (ball (0 : Phys × Phys) h)) := by
    apply (memLp_two_iff_lintegral
      (E.twoHoleChartColumn_stronglyMeasurable hn c R).aestronglyMeasurable.restrict).mpr
    rw [← ball_prod_same]
    exact E.lintegral_twoHoleChartColumn_lt_top hn c R hfit
  refine norm_sum_map_smear_le (E.twoHolePhysicalSmoothMask c R (32*δ)) V W hK
    (F := fun z => E.twoHolePhysicalSmoothMask c R δ (E.twoHoleChartColumn hn c R z))
    ((E.twoHolePhysicalSmoothMask c R δ).comp_memLp' col) hC ?_ ?_
  all_goals
    simp only [E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ (by linarith : 2*δ ≤ 32*δ)]
    rw [← ball_prod_same]
  · exact count
  · exact field

end ThermalCrystals.Ground.GroundCell
