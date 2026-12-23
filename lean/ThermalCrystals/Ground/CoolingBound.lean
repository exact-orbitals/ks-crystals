module

public import ThermalCrystals.Ground.CoolingExtraction
public import ThermalCrystals.Ground.RepresentedPotentialBound

/-!
# The cooling bound at a fixed density

For a density `n ≥ m > 0` with `Δn ∈ L²`, the potentials that represent `n` at inverse temperature
`β ≥ 1` are bounded in `L²`, and `v - Δn / (4n)` is bounded in `L³`, uniformly in `β`.
-/

open MeasureTheory Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Ground

/-- Let `n` be a continuous density with a positive lower bound and with `Δn = g` in `L²`. The
potentials that represent `n` at inverse temperature `β ≥ 1` are bounded in `L²`, and their
distances to `g / (4 n)` are bounded in `L³`. -/
theorem exists_coolingBound (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    (hfloor : ∃ c > (0 : ℝ), ∀ x, c ≤ n x) (lap : IsLaplacian A n g) (hg : MemLp g 2 μcell) :
    CoolingBound A n g := by
  obtain ⟨m, hm, floor⟩ := hfloor
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hn.continuousOn
  obtain ⟨P, C, bound⟩ := represented_potential_bound A (M := n x₀) (K := lpNorm g 2 μcell)
    one_pos hm
  exact ⟨1, one_pos, P, C, fun hβ v B => bound hβ B hn lap
    (fun x => ⟨floor x, hx₀ (mem_univ x)⟩) hg (ofReal_lpNorm hg).ge⟩

end ThermalCrystals.Ground
