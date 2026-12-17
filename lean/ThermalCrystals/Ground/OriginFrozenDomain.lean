import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar
import ThermalCrystals.Ground.TheoremJBSourceColumn
import ThermalCrystals.Ground.TwoHoleProductEquation
import ThermalCrystals.Ground.GenericTwoTagExteriorColumn
import ThermalCrystals.Ground.GenericTwoTagExteriorMask

/-! The unmasked spectator graph is already square-integrable. Project this
graph in the first tag, then insert the physical mask at its own radius. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport SharedWard
open private GroundCell.mem_chartRegion from ThermalCrystals.Ground.TheoremJBSourceColumn

private theorem frozen_pull_integrable {H : Type*} [NormedAddCommGroup H]
    (S : Lattice) (X Y : Cell) {ρ : ℝ} (fit : ‖toCoordCLM S‖ * ρ < 1 / 2)
    (q : Lp H 2 ((cellMeasure S).prod (cellMeasure S))) :
    IntegrableOn (fun z : Phys × Phys => q (X+greenProjection S z.1,Y+greenProjection S z.2))
      (ball 0 ρ) := by
  let b := fun k => toCoord S 0 k - 1 / 2
  let : (cellMeasure S).IsAddLeftInvariant := by unfold cellMeasure; infer_instance
  have cv := project_chart_preserving S b
  have hx := (measurePreserving_add_left (cellMeasure S) X).comp cv
  have hy := (measurePreserving_add_left (cellMeasure S) Y).comp cv
  have pulled := (Lp.memLp q).comp_measurePreserving (hx.prod hy)
  rw [Measure.prod_restrict] at pulled
  have sub : ball (0 : Phys × Phys) ρ ⊆ hardyChartRegion S b ×ˢ hardyChartRegion S b := by
    rw [← ball_prod_same]
    exact fun _ h => ⟨GroundCell.mem_chartRegion S fit h.1,GroundCell.mem_chartRegion S fit h.2⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : Phys × Phys) ρ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact (pulled.mono_measure (Measure.restrict_mono_set _ sub)).integrable one_le_two

private theorem frozen_lift_eval {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (I : H →L[ℂ] K) {V : Phys × Phys → H} {F : Phys × Phys → K}
    {ρ : ℝ} (hV : IntegrableOn V (ball (0 : Chart 0) ρ))
    (eq : (fun z => I (V z)) =ᵐ[volume.restrict (ball (0 : Chart 0) ρ)] F)
    (d : ℕ) (a : Fin (2*d+1)) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) ρ),
      I (degreeLift d a V z) = degreeLift d a F z := by
  filter_upwards [ae_angCoeff_clm (d := d) I ⟨d,a⟩ hV,degreeLift_congr_ae_ball a eq]
    with z hz he
  refine Eq.trans ?_ he
  simp only [degreeLift,I.map_smul_of_tower,hz]

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3-2

theorem frozen_coeff_domain (hn : 2 ≤ M.q*l^3) (c R : Phys)
    {s L : ℝ} (hs : 0 < s) (fit : ‖toCoordCLM S‖ * L < 1 / 2)
    (d : ℕ) (a : Fin (2*d+1)) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      TwoHoleFormDomain (cellPoint S c) (cellPoint S R) (s/(l:ℝ))
        (E.twoHolePhysicalSmoothMask c R s (E.twoHoleHarmonicCoeff hn c R d a ‖z.1‖ z.2)) := by
  let X := cellPoint S c
  let Y := cellPoint S R
  obtain ⟨q,eq⟩ := E.exists_twoColumnSpectatorGraph hn X Y
  let V := fun z : Phys × Phys => q (X+greenProjection S z.1,Y+greenProjection S z.2)
  let I := twoHoleExteriorEmbed S N X Y 0
  have ev : (fun z => I (V z)) =ᵐ[volume] E.twoHoleChartColumn hn c R := by
    filter_upwards [ae_twoHoleChart S X Y eq] with z hz
    exact congrArg (fun t : ExteriorTagJet S N => t none) hz
  have hδ : 0 < s/(l:ℝ) := div_pos hs (Nat.cast_pos.mpr hl)
  have hv : IntegrableOn V (ball 0 L) := frozen_pull_integrable S X Y fit q
  filter_upwards [frozen_lift_eval I hv (ae_restrict_of_ae ev) d a] with z hz
  have dom := twoHoleExteriorEmbed_domain
    (twoHoleExteriorCut S N X Y hδ (degreeLift d a V z))
  rw [twoHoleExteriorEmbed_cut] at dom
  change TwoHoleFormDomain X Y (s/(l:ℝ))
    (twoHoleSmoothMask S N X Y (s/(l:ℝ)) (I (degreeLift d a V z))) at dom
  rw [hz] at dom
  exact dom

end GroundCell
end ThermalCrystals.Ground
