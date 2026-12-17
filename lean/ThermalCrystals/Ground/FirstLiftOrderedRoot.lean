import ThermalCrystals.Ground.FirstLiftOrdered
import ThermalCrystals.Ground.TheoremJTestedEqBSource

/-! # Identify the ordered source with the actual signed fine multiplier -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap ColumnEngine PhysicalBoundary Transport GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K₀" => ColumnSpace' S (M.q*l^3-2)

private theorem firstLift_fine_integrable (hn : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green)
    (c R : Phys) (ζ δ : ℝ) {r : ℝ} (fit : ‖toCoordCLM S‖ * r < 1/2)
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hn g c R δ z.1 z.2)
      (closedBall 0 r)) :
    IntegrableOn (fun z : Phys × Phys =>
      E.twoHoleBMultiplier hn g c R δ z.1 z.2 (E.twoHoleGaugedColumn hn c R ζ z)) (ball 0 r) := by
  have eq : ball (0 : Phys × Phys) r = ball (0 : Phys) r ×ˢ ball (0 : Phys) r := by
    ext z
    simp only [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,mem_prod]
  have mass := E.lintegral_twoHoleChartColumn_lt_top hn c R fit
  rw [← eq] at mass
  have col : MemLp (E.twoHoleChartColumn hn c R) 2 (volume.restrict (ball 0 r)) :=
    (memLp_two_iff_lintegral
    (E.twoHoleChartColumn_stronglyMeasurable hn c R).aestronglyMeasurable).mpr mass
  letI : IsFiniteMeasure ((volume : Measure (Phys × Phys)).restrict (ball 0 r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨B,bd⟩ := (isCompact_closedBall (0 : Phys × Phys) r).exists_bound_of_continuousOn cont
  have hi := E.integrableOn_twoHoleBMultiplier_column hn g c R δ (cont.mono ball_subset_closedBall)
    (fun z hz => bd z (ball_subset_closedBall hz)) (col.integrable (by norm_num))
  let a (z : Phys × Phys) := Real.exp (ζ * ‖z.2‖)
  have ha : Continuous a := by unfold a; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Phys × Phys) r).exists_bound_of_continuousOn ha.continuousOn
  have integ := Integrable.bdd_smul (𝕜 := ℝ) (φ := a) hi C ha.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => hC z (ball_subset_closedBall hz))
  exact integ.congr (ae_of_all _ fun z =>
    ((E.twoHoleBMultiplier hn g c R δ z.1 z.2).map_smul_of_tower
      (a z) (E.twoHoleChartColumn hn c R z)).symm)

end ThermalCrystals.Ground.GroundCell