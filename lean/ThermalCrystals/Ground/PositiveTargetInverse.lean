module

public import ThermalCrystals.Ground.CoolingGroundField
public import ThermalCrystals.Ground.LocalGauge
public import ThermalCrystals.Ground.DensityFloor
public import ThermalCrystals.PrimitiveMotifNuclearBounds

/-!
# The ground-state inverse for a density with a positive minimum

A continuous density with a positive minimum and a Laplacian in `L²` is the density of a ground
state at Fermi level zero, with a potential `v` in `L²` such that `v - Δn/(4n)` is in `L³`. The
potential is a limit of the potentials at positive temperature as the temperature tends to zero. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

/-- Let `n` be continuous with a positive minimum, with integral `q` and Laplacian `g ∈ L²`, and let
the potentials that represent `n` at positive temperature obey the bound that is uniform in the
temperature. Then some `v ∈ L²` represents `n` in the ground state with Fermi level zero, and
`v - g/(4n)` is in `L³`. -/
theorem positive_target_ground_inverse_of_cooling_bound (A : Lattice) {q : ℝ} {n g : Cell → ℝ}
    (hn : Continuous n) (hfloor : ∃ c > (0 : ℝ), ∀ x, c ≤ n x)
    (hmass : A.vol * (∫ x, n x ∂μcell) = q) (lap : IsLaplacian A n g) (hg : MemLp g 2 μcell)
    (bound : CoolingBound A n g) :
    ∃ (v : Cell → ℝ) (G : GroundOccupation A v 0 q),
      MemLp v 2 μcell ∧ G.density =ᵐ[μcell] n ∧
        MemLp (fun x => v x - g x / (4 * n x)) 3 μcell := by
  obtain ⟨c, hc, hcn⟩ := hfloor
  subst hmass
  obtain ⟨w, G, hw, hwr, hG⟩ := cooling_ground_occupation A hn hc hcn lap hg bound
  exact ⟨w, G, hw, hG, hwr⟩

end ThermalCrystals.Ground
