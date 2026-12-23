module

public import ThermalCrystals.Ground.FibreUniqueness
public import ThermalCrystals.Ground.GroundLimitRemainder

/-! # Uniqueness of the potential among Kato potentials at any filling -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open Uniqueness

/-- Two potentials with the same density have the same filling and differ by a constant. -/
theorem GroundOccupation.eq_add_const_of_density_eq {L : Lattice}
    {v w n : Cell → ℝ} {μ μ' q q' : ℝ}
    (G : GroundOccupation L v μ q) (W : GroundOccupation L w μ' q')
    (hv : MemLp v 2 μcell) (hw : Kato L w) (bound : StrictZoneFormBound L w)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (hG : G.density =ᵐ[μcell] n) (hW : W.density =ᵐ[μcell] n) :
    q' = q ∧ ∃ c : ℝ, w =ᵐ[μcell] fun x => v x+c := by
  have fill := (W.filling_eq_of_density hW).trans (G.filling_eq_of_density hG).symm
  subst q'
  exact ⟨rfl, Ground.eq_add_const_of_density_eq L G W hv hw bound hn hpos hG hW⟩

end ThermalCrystals.Ground
