import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveCut
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailRadial

/-! # Physical fourth derivatives after deleting the low angular modes

The target at m+5 and the IMS column at m+4 have the same tag cutoff.
The auxiliary plateau is used only to differentiate in the interior of
the original ball. No cost depends on the cell or the angular threshold.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private local_tag_pad from ThermalCrystals.Ground.OneHoleJetLiftLocalSigned
open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private LiftRegularity.physical_order_three from ThermalCrystals.Ground.OneHoleJetLiftLocalEven

private theorem tail_read_cut {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {r : ℝ} (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ ball 0 r)
    (K : H →L[ℝ] H) (u : Column 3 H) {f : Phys → H}
    (read : ∀ᵐ x ∂volume, x ∈ ball 0 r → u x = f x) :
    ∀ᵐ x ∂volume, tagMaskedColumn φ K u x = φ x • K (f x) := by
  filter_upwards [tagMaskedColumn_ae φ K u,read] with x e h
  rw [e]
  by_cases hx : x ∈ ball (0:Phys) r
  · rw [h hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun t => hx (inside t)),zero_smul,zero_smul]

end ThermalCrystals.Ground
