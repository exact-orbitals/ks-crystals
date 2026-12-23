module

public import ThermalCrystals.TaggedHessianCost
public import ThermalCrystals.SmoothMultiplierKinetic
public import ThermalCrystals.SpectatorLocalOrbitalRows
public import ThermalCrystals.GibbsFermionMembership

/-! # All electrons have the same tagged Hessian -/

@[expose] public noncomputable section
namespace ThermalCrystals.Spectator

/-- For an antisymmetric function the norms of the second derivatives in two electrons are equal.
-/
theorem tagged_second_norm_eq (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (alt : u∈FermionSpace S N) (i j : Fin N) (a : Fin 3) :
    ‖WeightedDerivatives.second S u i a‖^2 = ‖WeightedDerivatives.second S u j a‖^2 := by
  let w (p : OrbitalIndex) := (S.momentum 0 p.2 a)^4
  have eqn (i) : ‖WeightedDerivatives.second S u i a‖^2 = tagFourierMean S u w i := by
    rw [←(hasSum_norm_sectorCoeff_sq _ (WeightedDerivatives.second S u i a)).tsum_eq]
    apply tsum_congr
    intro p
    rw [SmoothMultiplier.second_coefficient S u hu]
    simp only [w,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  exact (eqn i).trans ((tagFourierMean_eq S u alt w i j).trans (eqn j).symm)

end ThermalCrystals.Spectator
