import ThermalCrystals.Ground.GenericTwoTagExteriorColumn
import ThermalCrystals.Ground.GenericTwoTagExteriorMask
import ThermalCrystals.Ground.TwoHoleProductEquation

/-! # The squared physical ground-column test in the exterior spectator form domain -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard ColumnEngine
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "nspec" => M.q*l^3-2

set_option maxHeartbeats 700000 in
/-- The wider spectator cutoff and the two padded scalar tag cutoffs give an actual L²
vector in the exterior Hilbert graph, before testing the physical equation. -/
theorem exists_twoColumnExteriorChart (Γ : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
    (c R : Cell) {δ : ℝ} (hδ : 0<δ) (b b' : Fin 3 → ℝ)
    {χ η : Phys → ℝ} (sχ : Continuous χ) (sη : Continuous η) (cχ : HasCompactSupport χ)
    (cη : HasCompactSupport η) (iχ : tsupport χ ⊆ hardyChartRegion S b) (iη : tsupport η ⊆ hardyChartRegion S b') :
    ∃ q : Lp (twoHoleExteriorGraph S nspec c R δ) 2 (volume : Measure (ProductChartSpace 6)),
      (fun z => twoHoleExteriorEmbed S nspec c R δ (q z)) =ᵐ[volume] fun z =>
        twoHoleSmoothMask S nspec c R δ (twoTagChartLift S χ η (Γ.twoColumn hN) (jointTagCoords z)) := by
  obtain ⟨p,hp⟩ := Γ.exists_twoColumnSpectatorGraph hN c R
  let B := twoHoleExteriorCut S nspec c R hδ
  let rot := jointTagCoords
  have mem := (twoTagChartLift_memLp S b b' sχ sη cχ cη iχ iη (B.comp_memLp p)).comp_measurePreserving
    jointTagCoords_preserving
  refine ⟨mem.toLp _,?_⟩
  have good : ∀ᵐ z : Phys × Phys ∂volume, (p (greenProjection S z.1,greenProjection S z.2)).val =
      Γ.twoColumnSpectatorJet hN (greenProjection S z.1,greenProjection S z.2) := by
    simpa only [zero_add] using ae_twoHoleChart S 0 0 hp
  filter_upwards [mem.coeFn_toLp,jointTagCoords_preserving.quasiMeasurePreserving.ae good] with z hv hz
  rw [hv]
  change twoHoleExteriorEmbed S nspec c R δ ((χ (rot z).1*η (rot z).2) • B (p _)) =
    twoHoleSmoothMask S nspec c R δ ((χ (rot z).1*η (rot z).2) • Γ.twoColumn hN _)
  rw [ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,twoHoleExteriorEmbed_cut]
  change _ • twoHoleSmoothMask S nspec c R δ ((p _).val none) = _
  exact congrArg (fun v : ExteriorTagJet S nspec =>
    (χ (rot z).1*η (rot z).2) • twoHoleSmoothMask S nspec c R δ (v none)) hz

end GroundCell
end ThermalCrystals.Ground
