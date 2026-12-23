module

public import ThermalCrystals.MainDefinitions

/-! # Canonical Gibbs weights

The partition sum, the normalized weights and the free energy of a countable family of energies,
listed with multiplicity, and their behaviour under a common energy shift. -/

open scoped BigOperators

@[expose] public noncomputable section

namespace ThermalCrystals

variable {ι : Type*}

/-- The canonical free energy `F = -(log Z) / β`. -/
def canonicalFreeEnergy [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) : ℝ :=
  -(Real.log (canonicalPartition G)) / G.β

/-- The partition sum of a nonempty family is strictly positive. -/
theorem canonicalPartition_pos [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) :
    0 < canonicalPartition G := by
  exact G.summable.tsum_pos (fun i => (Real.exp_pos _).le)
    (Classical.arbitrary ι) (Real.exp_pos _)

/-- The normalized Gibbs weights are summable. -/
theorem canonicalGibbs_summable [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) :
    Summable (canonicalGibbs G) :=
  G.summable.div_const (canonicalPartition G)

/-- Every canonical Gibbs weight is strictly positive. -/
theorem canonicalGibbs_pos [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) (i : ι) :
    0 < canonicalGibbs G i :=
  div_pos (Real.exp_pos _) (canonicalPartition_pos G)

/-- The canonical Gibbs weights sum to one. -/
theorem canonicalGibbs_sum_one [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) :
    (∑' i, canonicalGibbs G i) = 1 := by
  change (∑' i, Real.exp (-G.β * G.energy i) / canonicalPartition G) = 1
  rw [tsum_div_const]
  exact div_self (ne_of_gt (canonicalPartition_pos G))

end ThermalCrystals
