import ThermalCrystals.Ground.CoolingGroundField
import ThermalCrystals.Ground.GaugeLocal
import ThermalCrystals.Ground.Contact
import ThermalCrystals.Ground.WeakCellL3Bridge

/-!
# The positive-target ground inverse, reduced to the cooling bound

For a continuous `W^{2,2}` target
with a positive floor and filling `q`, the cooling limit of the fixed-target warm inverses is a
ground occupation at filling `q` whose density is the target and whose cubic residual is finite.

The only input not proved here is the β-uniform a priori bound `FixedTargetCoolingBound A n g`
It is a definition of this development, not a published theorem.
It is a hypothesis of each statement below, which are reductions.

* `positive_target_ground_inverse_of_cooling_bound`: the inverse statement, with the cubic
  residual for the same witness, given the bound for the target and its Laplacian.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace ThermalCrystals.Ground

/-- **Positive-target ground inverse, given the cooling bound.** A continuous target `n` with a
positive floor, filling `q` and Laplacian `g ∈ L²`, for which the fixed-target cooling family
obeys the β-uniform bound, is the density of a ground occupation at filling `q` and chemical
level `0` of an `L²` potential `v` whose cubic residual `v - g / (4 n)` is in `L³`. -/
theorem positive_target_ground_inverse_of_cooling_bound (A : Lattice) {q : ℝ} {n g : Cell → ℝ}
    (hn : Continuous n) (hfloor : ∃ c > (0 : ℝ), ∀ x, c ≤ n x)
    (hmass : A.vol * (∫ x, n x ∂μcell) = q) (lap : IsLaplacian A n g) (hg : MemLp g 2 μcell)
    (bound : FixedTargetCoolingBound A n g) :
    ∃ (v : Cell → ℝ) (μ : ℝ) (G : GroundOccupation A v μ q),
      MemLp v 2 μcell ∧ G.density =ᵐ[μcell] n ∧
        MemLp (fun x => v x - g x / (4 * n x)) 3 μcell := by
  obtain ⟨c, hc, hcn⟩ := hfloor
  subst hmass
  obtain ⟨w, G, hw, hwr, hG⟩ := cooling_ground_occupation A hn hc hcn lap hg bound
  exact ⟨w, 0, G, hw, hG, hwr⟩

variable {Λ : Lattice}

end ThermalCrystals.Ground
