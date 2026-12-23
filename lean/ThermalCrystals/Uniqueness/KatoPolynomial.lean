module

public import ThermalCrystals.Uniqueness.CellLower
public import ThermalCrystals.Uniqueness.Cutoff
public import ThermalCrystals.Uniqueness.FourierModesCartesian
public import ThermalCrystals.Uniqueness.FourierFinite

/-! The periodic Kato condition does not depend on the values on a null set. -/

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ContDiff ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- A function that equals a periodic Kato potential almost everywhere is a periodic Kato
potential. -/
theorem kato_ae_transfer (L : Lattice) {v w : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) (he : v =ᵐ[μcell] w) : ThermalCrystals.Kato L w := by
  refine ⟨hv.1.congr he, ?_⟩
  have hl := ae_lift_eq_of_ae L he
  intro ε hε
  obtain ⟨r,hr,hb⟩ := hv.2 ε hε
  refine ⟨r,hr,fun x => ?_⟩
  have hi : (∫⁻ y in Metric.ball x r, ENNReal.ofReal (|L.lift w y| / dist x y)) =
      ∫⁻ y in Metric.ball x r, ENNReal.ofReal (|L.lift v y| / dist x y) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hl] with y hy
    rw [hy]
  rw [hi]
  exact hb x

end ThermalCrystals.Uniqueness
