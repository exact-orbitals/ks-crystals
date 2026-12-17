import ThermalCrystals.Ground.CrossRadiusCoefficientOfTrace
import ThermalCrystals.Ground.ColdPhysicalLimit
import ThermalCrystals.Ground.ColdWeightedRow
import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.FrequencyBounds
import ThermalCrystals.Ground.ContactDegree
import ThermalCrystals.Ground.CFinalProfile

/-!
# Helpers for the surviving coefficient of a bad sequence

* `GroundSequence.tail`: the tail of a ground sequence from index `J` on.
* `crossRadiusI_cfinalProfile_pos`: `0 < crossRadiusI m cfinalProfile`.
* `limit_zero_of_bad`: the limit of a uniformly convergent subsequence of a bad sequence vanishes
  at the centre.
which vanishes at `c`.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-- The tail of a ground sequence from index `J` on. -/
def GroundSequence.tail {M : NeutralMotif Λ} (G : GroundSequence M) (J : ℕ) : GroundSequence M :=
  G.subsequence (fun j => j + J) fun _ _ h => Nat.add_lt_add_right h J

theorem crossRadiusI_cfinalProfile_pos (m : ℕ) : 0 < crossRadiusI m cfinalProfile := by
  have hne := (exists_crossRadiusProfile m).normalization_ne
  have hnn : 0 ≤ crossRadiusI m cfinalProfile := by
    unfold crossRadiusI
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    exact mul_nonneg (pow_pos (show (0 : ℝ) < t from ht) _).le (cfinalProfile_nonneg t)
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- The limit of a uniformly convergent subsequence of a bad sequence vanishes at the centre. -/
theorem limit_zero_of_bad {M : NeutralMotif Λ} (G : GroundSequence M) (x : Cell)
    (hbad : Tendsto (fun j => G.density j x) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {n : Cell → ℝ} (hn : TendstoUniformly (G.density ∘ φ) n atTop) : n x = 0 :=
  tendsto_nhds_unique (hn.tendsto_at x) (hbad.comp hφ.tendsto_atTop)

end ThermalCrystals.Ground
