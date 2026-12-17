import ThermalCrystals.Ground.TwoHoleProductEquation
import ThermalCrystals.Ground.GenericTwoTagExteriorColumn
import ThermalCrystals.Ground.GenericTwoTagExteriorMask
import ThermalCrystals.Ground.TwoHoleLiftStatements
import ThermalCrystals.Ground.TheoremJFormTransfer

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q * l ^ 3 - 2

/-- The form-domain input is independent of both the smear and the choice of
form realization. The physical mask width is reduced by the side length. -/
theorem smear_column_domain (hn : 2 ≤ M.q * l ^ 3) (c R : Phys) {σ b : ℝ} (hσ : 0 < σ)
    (hb : b ≤ σ/(l:ℝ)) :
    ∀ᵐ z ∂(volume : Measure (Phys × Phys)),
      TwoHoleFormDomain (cellPoint S c) (cellPoint S R) b
        (E.twoHolePhysicalSmoothMask c R σ (E.twoHoleChartColumn hn c R z)) := by
  let X := cellPoint S c
  let Y := cellPoint S R
  have pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hδ := div_pos hσ pos
  obtain ⟨u,eu⟩ := E.exists_twoColumnSpectatorGraph hn X Y
  filter_upwards [ae_twoHoleChart S X Y eu] with z e
  let p := (X+greenProjection S z.1,Y+greenProjection S z.2)
  have ev : twoHoleExteriorEmbed S N X Y 0 (u p) = E.twoHoleChartColumn hn c R z :=
    congrArg (fun j : ExteriorTagJet S N => j none) e
  have dom := twoHoleExteriorEmbed_domain (twoHoleExteriorCut S N X Y hδ (u p))
  rw [twoHoleExteriorEmbed_cut, ev] at dom
  exact TwoHoleFormDomain.anti hb dom

end ThermalCrystals.Ground.GroundCell
