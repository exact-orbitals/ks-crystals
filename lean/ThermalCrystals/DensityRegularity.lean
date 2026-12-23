module

public import ThermalCrystals.PositiveTemperature
public import ThermalCrystals.Ground.GroundLimitRemainder
public import ThermalCrystals.Ground.InvariantMixture

/-!
# Two derivatives of a density limit

Every density limit of a crystal, at positive temperature and in the ground state, has a
continuous density with a square-integrable Laplacian, and the nuclear singularities of that
Laplacian are those of `-4 V n` up to a remainder in `L³`.
-/

open MeasureTheory Filter
open scoped ENNReal

@[expose] public noncomputable section
namespace ThermalCrystals

/-- **Two derivatives.** Let `V` be the nuclear potential of a crystal for a periodic Green
function `G`, and let `ν` be a density limit, at some `β > 0` or of ground states. Then `ν` has
a continuous density `n` with Laplacian `g ∈ L²`, and `g + 4 V n ∈ L³`. -/
theorem density_limit_regularity {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) {ν : Measure Cell}
    (limit : (∃ β t, 0 < β ∧ Interacting.IsGibbsLimit M β t ν) ∨
      Ground.IsGroundLimit M ν) :
    ∃ (n : C(Cell, ℝ)) (g : Cell → ℝ), (∀ x, 0 ≤ n x) ∧
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) ∧
      IsLaplacian Λ n g ∧ MemLp g 2 μcell ∧
      MemLp (fun x => g x + 4 * Interacting.nuclear Λ M G x * n x) 3 μcell := by
  rcases limit with ⟨β, t, hβ, hν⟩ | hν
  · obtain ⟨n, g, rep, ⟨m, hm, floor⟩, regular⟩ := hν.regular_density hβ hG
    exact ⟨n, g, fun x => hm.le.trans (floor x), rep, regular⟩
  · have := hν.1
    obtain ⟨S, hS⟩ := hν.exists_sequence
    exact hS.regular_density hG

end ThermalCrystals
