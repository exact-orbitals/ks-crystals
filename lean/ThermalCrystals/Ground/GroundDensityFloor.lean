module

public import ThermalCrystals.Ground.DensityFloor
public import ThermalCrystals.Ground.AveragedRotationContactBound
public import ThermalCrystals.Ground.InvariantMixture
public import ThermalCrystals.Ground.SurvivingTraceContradiction
public import ThermalCrystals.Ground.SurvivingTraceDecay

/-! # Uniform positivity of the ground-state densities

If the density vanished at a point along a ground sequence, a surviving trace would exist there.
Its contact at the other nuclei tends to zero and is bounded below, a contradiction. -/

@[expose] public noncomputable section

open Filter Topology

namespace ThermalCrystals.Ground

open Interacting Transport

namespace AveragedRotation

/-- No surviving trace exists: at one fixed `D` the contact lower bound contradicts the decay of
the contact at every nucleus other than the centre. -/
theorem survivingTrace_false {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) : False := by
  obtain ⟨ν, hν, hContact⟩ := contact_lower_bound T
  obtain ⟨D, hD, hD₀⟩ := (hContact.and (eventually_gt_atTop (0 : ℝ))).exists
  exact contact_lower_bound_contradiction T D
    (fun p _ hp ρ hρ => cutoffSecondElectronDensity_tendsto_zero T p hp hρ)
    ⟨ν * D ^ 3, mul_pos hν (pow_pos hD₀ 3), hD⟩

end AveragedRotation

/-- For every point `x` of the cell there are `b > 0` and `L₀` such that the continuous density of
every invariant ground state of every supercell of size `l ≥ L₀` is at least `b` at `x`. -/
theorem GroundCell.exists_floor {Λ : Lattice} (M : NeutralMotif Λ) (x : Cell) :
    ∃ b > (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (n : Cell → ℝ), E.IsDensity n → b ≤ n x := by
  refine exists_floor_of_no_zero M x fun G hZero => ?_
  obtain ⟨c, rfl⟩ := greenProjection_surjective Λ x
  obtain ⟨T⟩ := exists_survivingTrace M c G hZero
  exact AveragedRotation.survivingTrace_false T

/-- **No zeros in the ground state.** For every point `x` of the cell there are `b > 0` and `L₀`
such that every mixture of ground states of every supercell of size `l ≥ L₀` has a continuous
density that is at least `b` at `x`. -/
theorem ground_density_floor {Λ : Lattice} (M : NeutralMotif Λ) (x : Cell) :
    ∃ b > (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundMixture M l hl,
      ∃ n : C(Cell, ℝ), (∀ y, 0 ≤ n y) ∧
        E.primitiveMeasure = (cellMeasure Λ).withDensity (fun y => ENNReal.ofReal (n y)) ∧
        b ≤ n x := by
  obtain ⟨b, hb, L₀, floor⟩ := GroundCell.exists_floor M x
  refine ⟨b, hb, L₀, fun l hl large E => ?_⟩
  obtain ⟨E', same⟩ := E.exists_invariant
  obtain ⟨n, hn⟩ := E'.exists_isDensity
  have mass : E'.primitiveMeasure = (cellMeasure Λ).withDensity fun y => ENNReal.ofReal (n y) :=
    hn.2.2.trans (physDensityMeasure_eq Λ n)
  exact ⟨⟨n, hn.1⟩, hn.2.1, same.symm.trans mass, floor l hl large E' n hn⟩

end ThermalCrystals.Ground
