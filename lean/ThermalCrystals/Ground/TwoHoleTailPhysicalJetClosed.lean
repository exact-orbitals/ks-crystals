import ThermalCrystals.Ground.TwoHoleTailPhysicalTransverseGraph
import ThermalCrystals.Ground.TwoHoleTailAssemblyWeakClosed

/-! The physical transverse chart supplies the assembly's full-jet weak closedness. -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace.SeparableSpace (Jet Q K)]

/-- Close the full physical jet before projecting to its directional graph memberships. -/
theorem chart_jetClosed (E : Q →L[ℂ] Lp K 2 (volume : Measure Phys)) (inj : Function.Injective E) :
    (chart E inj).fibre.JetClosed := by
  intro q q' d d' hq hd hmem
  exact chart_dy_of_weakTo E inj
    (v := fun n x => E (q n x)) (v' := fun x => E (q' x)) hq hd
    (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => rfl) hmem

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
