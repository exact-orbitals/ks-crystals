import Mathlib

/-!
# Normalization and energy shifts of canonical Gibbs weights

This file formalizes the scalar content of the canonical Gibbs state.  Energies are indexed rather than
listed as distinct values, so finite spectra and multiplicities are included.
The summability field makes every partition sum and normalized weight meaningful.
-/

open scoped BigOperators

noncomputable section

namespace ThermalCrystals

variable {ι : Type*}

/-- A nonempty countable family of real energies at a positive inverse temperature,
with a summable Boltzmann-weight family. -/
structure CanonicalGibbsData (ι : Type*) [Countable ι] [Nonempty ι] where
  β : ℝ
  energy : ι → ℝ
  beta_pos : 0 < β
  summable : Summable fun i => Real.exp (-β * energy i)

/-- The partition sum `Z = ∑' i, exp (-β * E i)`. -/
def canonicalPartition [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) : ℝ :=
  ∑' i, Real.exp (-G.β * G.energy i)

/-- The canonical Gibbs weight `exp (-β * E i) / Z`. -/
def canonicalGibbs [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) (i : ι) : ℝ :=
  Real.exp (-G.β * G.energy i) / canonicalPartition G

/-- The canonical free energy `F = -(log Z) / β`. -/
def canonicalFreeEnergy [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) : ℝ :=
  -(Real.log (canonicalPartition G)) / G.β

/-- The Boltzmann weight after a common energy shift factors out `exp (-β * c)`. -/
theorem canonicalBoltzmann_shift (β E c : ℝ) :
    Real.exp (-β * (E + c)) = Real.exp (-β * c) * Real.exp (-β * E) := by
  rw [← Real.exp_add]
  congr 1
  ring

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

/-- Add a common constant to every energy.  Shifted summability is proved by
factoring out the strictly positive scalar `exp (-β * c)`. -/
def CanonicalGibbsData.shift [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) (c : ℝ) :
    CanonicalGibbsData ι where
  β := G.β
  energy := fun i => G.energy i + c
  beta_pos := G.beta_pos
  summable := by
    refine (G.summable.mul_left (Real.exp (-G.β * c))).congr fun i => ?_
    exact (canonicalBoltzmann_shift G.β (G.energy i) c).symm

/-- A common energy shift multiplies the partition sum by `exp (-β * c)`. -/
theorem canonicalPartition_shift [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) (c : ℝ) :
    canonicalPartition (G.shift c) = Real.exp (-G.β * c) * canonicalPartition G := by
  change (∑' i, Real.exp (-G.β * (G.energy i + c))) =
    Real.exp (-G.β * c) * ∑' i, Real.exp (-G.β * G.energy i)
  rw [← tsum_mul_left]
  exact tsum_congr fun i => canonicalBoltzmann_shift G.β (G.energy i) c

/-- A common energy shift leaves every normalized Gibbs weight fixed. -/
theorem canonicalGibbs_shift [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) (c : ℝ) (i : ι) :
    canonicalGibbs (G.shift c) i = canonicalGibbs G i := by
  change Real.exp (-G.β * (G.energy i + c)) / canonicalPartition (G.shift c) =
    Real.exp (-G.β * G.energy i) / canonicalPartition G
  rw [canonicalBoltzmann_shift, canonicalPartition_shift]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))

/-- Two distinct finite energy levels, `0` and `1`. -/
def canonicalTwoLevelEnergy : Fin 2 → ℝ := ![0, 1]

/-- Non-vacuous finite input with distinct energies `0` and `1` and `β = 1`. -/
def canonicalTwoLevelData : CanonicalGibbsData (Fin 2) where
  β := 1
  energy := canonicalTwoLevelEnergy
  beta_pos := by norm_num
  summable := Summable.of_finite

end ThermalCrystals
