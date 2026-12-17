import ThermalCrystals.Ground.OneHoleJetLiftLocalCubicCollar
import ThermalCrystals.Ground.OneHoleJetLiftModeParity

/-! # The physical inputs to both sixth-order products

None denotes the quadratic row of the even column. A coordinate k
denotes the cubic row on the full column with xₖ included in θ.
Use the previous H⁵ rows, including the one at the lower IMS gate.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private axis_support from ThermalCrystals.Ground.OneHoleJetLiftLocalQuadCollar
open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private LiftRegularity.physical_order_three from ThermalCrystals.Ground.OneHoleJetLiftLocalEven

def oneHoleCubicColumn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : Phys → H) : Option (Fin 3) → Phys → H
  | none => oneHoleEvenPart f
  | some _ => f

def oneHoleCubicFamily {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ Z : ℝ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs : ℝ)
    (p q m : ℕ) (a : Option (Fin 3)) : OneHoleChartFamily M := fun l hl E =>
  let S := Λ.supercell l hl
  let z := cellPoint S c
  let b := oneHoleSmoothMask S (spectators M l) z (δ/4/(l:ℝ))
  let K := oneHoleLiftGateMap S z (δ/2/(l:ℝ)) (E.oneHoleWeightRep η hη c r_obs p q) (m+6)
  oneHoleCubicColumn (fun x => K (cuspGauge Z x • b (E.chartColumn c x))) a

end ThermalCrystals.Ground
