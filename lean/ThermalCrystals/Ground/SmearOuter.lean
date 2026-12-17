import ThermalCrystals.Ground.SmearColumn

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set

namespace ThermalCrystals.Ground.GroundCell
open Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- The pad and the evaluation of the lifted test use different outer masks. -/
theorem smear_outer (hn : 2 ≤ M.q * l ^ 3) (c R : Phys) {δ σ h : ℝ}
    (hδ : 0 < δ) (hσ : 2 * δ ≤ σ) (hfit : ‖toCoordCLM S‖ * h < 1 / 2)
    {K : Phys × Phys → ℝ} (hK : MemLp K 2 (volume.restrict (ball (0 : Phys × Phys) h))) :
    MemLp (fun z => E.twoHolePhysicalSmoothMask c R σ (E.twoHoleChartColumn hn c R z))
      2 (volume.restrict (ball (0 : Phys × Phys) h)) ∧
    E.twoHolePhysicalSmoothMask c R σ
      (∫ z in ball (0 : Phys × Phys) h, K z • E.twoHolePhysicalSmoothMask c R δ
        (E.twoHoleChartColumn hn c R z)) =
      ∫ z in ball (0 : Phys × Phys) h, K z • E.twoHolePhysicalSmoothMask c R σ
        (E.twoHoleChartColumn hn c R z) := by
  have col : MemLp (E.twoHoleChartColumn hn c R) 2
      (volume.restrict (ball (0 : Phys × Phys) h)) := by
    apply (memLp_two_iff_lintegral
      (E.twoHoleChartColumn_stronglyMeasurable hn c R).aestronglyMeasurable.restrict).mpr
    rw [← ball_prod_same]
    exact E.lintegral_twoHoleChartColumn_lt_top hn c R hfit
  refine ⟨(E.twoHolePhysicalSmoothMask c R σ).comp_memLp' col, ?_⟩
  have hi : Integrable (fun z => K z • E.twoHolePhysicalSmoothMask c R δ
      (E.twoHoleChartColumn hn c R z)) (volume.restrict (ball (0 : Phys × Phys) h)) :=
    memLp_one_iff_integrable.mp (hK.smul ((E.twoHolePhysicalSmoothMask c R δ).comp_memLp' col))
  rw [← (E.twoHolePhysicalSmoothMask c R σ).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with z
  exact ((E.twoHolePhysicalSmoothMask c R σ).map_smul_of_tower (K z)
    (E.twoHolePhysicalSmoothMask c R δ (E.twoHoleChartColumn hn c R z))).trans
      (congrArg (K z • ·) (E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ hσ _))

end ThermalCrystals.Ground.GroundCell
