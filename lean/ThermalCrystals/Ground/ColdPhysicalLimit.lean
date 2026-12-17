import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.ColdWeightedRow
import ThermalCrystals.Ground.GroundNonvacuity

/-! # Weak subsequential limits of physical ground ensembles -/

noncomputable section
open MeasureTheory Filter Topology
namespace ThermalCrystals.Ground

/-- Restrict a ground sequence to the indicated indices, retaining its physical ensembles and densities. -/
def GroundSequence.subsequence {Λ : Lattice} {M : NeutralMotif Λ} (G : GroundSequence M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : GroundSequence M where
  size j := G.size (φ j)
  size_pos j := G.size_pos (φ j)
  size_tendsto := G.size_tendsto.comp hφ.tendsto_atTop
  ensemble j := G.ensemble (φ j)
  density j := G.density (φ j)
  isDensity j := G.isDensity (φ j)

/-- Along a strictly increasing subsequence, the folded primitive measures of
any given ground sequence converge against every continuous test function. -/
theorem GroundSequence.exists_convergent_subsequence {Λ : Lattice} {M : NeutralMotif Λ}
    (G : GroundSequence M) :
    ∃ (φ : ℕ → ℕ) (ν : Measure Cell) (hφ : StrictMono φ),
      IsFiniteMeasure ν ∧ (G.subsequence φ hφ).Converges ν := by
  obtain ⟨C, l₀, bound⟩ := (groundRowInputs_of_physical_count (groundCountExpMoment_physical M)).1
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (G.size_tendsto.eventually_ge_atTop l₀)
  let tail (j : ℕ) := G.density (j + J)
  obtain ⟨τ, ν, hτ, hν, weak⟩ := ground_density_measure_subseq Λ M.q tail
    (fun j => (G.isDensity (j + J)).1)
    (fun j => (G.isDensity (j + J)).2.1)
    (fun j => (G.isDensity (j + J)).mass)
    ⟨C, fun j => bound _ _ (hJ _ (Nat.le_add_left J j)) _ _ (G.isDensity (j + J))⟩
  let φ j := τ j + J
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hτ h) J
  refine ⟨φ, ν, hφ, hν, fun f => ?_⟩
  change Tendsto (fun j => ∫ x, f x ∂(G.ensemble (τ j + J)).primitiveMeasure) atTop _
  simpa only [fun i => (G.isDensity i).test f] using weak f

/-- Every neutral motif admits a finite physical ground limit. The witnesses
are a subsequence of actual supercell ensembles at sizes `j + 1`. -/
theorem exists_physicalGroundLimit {Λ : Lattice} (M : NeutralMotif Λ) :
    ∃ ν : Measure Cell, IsFiniteMeasure ν ∧ ∃ G : GroundSequence M, G.Converges ν := by
  let G := GroundSequence.ofCells (M := M) (fun j => j + 1) (fun j => Nat.le_add_left 1 j)
    (tendsto_add_atTop_nat 1) (fun j => (GroundCell.nonempty M (j + 1) _).some)
  obtain ⟨φ, ν, hφ, hν, hG⟩ := G.exists_convergent_subsequence
  exact ⟨ν, hν, G.subsequence φ hφ, hG⟩

end ThermalCrystals.Ground
