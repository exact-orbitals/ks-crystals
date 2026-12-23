module

public import ThermalCrystals.GibbsLocalField
public import ThermalCrystals.CountCalibratedChartBuild
public import ThermalCrystals.CountCalibratedCoulomb
public import ThermalCrystals.CountCalibratedKinetic
public import ThermalCrystals.StateEstimates

/-! # The basic estimates of the Gibbs states

The number of electrons in a ball has an exponential moment, uniformly in the supercell and the
centre. Together with detailed balance and the bound of the field energy this gives the bound of the
second derivatives, the bound of the forces, and the signed equation of the density. -/

@[expose] public section

namespace ThermalCrystals.Interacting

/-- **The exponential moment of the count** in the Gibbs states: for every radius `R` there are
`c > 0` and `C` such that `⟨exp (c N_B^{5/4})⟩ ≤ C` for every ball `B` of radius `R`. -/
theorem gibbs_count_exp_moment {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    CountExpMoment (gibbsStates M β) := by
  obtain ⟨W, -, d, main⟩ := count_exp_moment_of_calibrated_estimates Λ
  have energy := calibrated_energy_bound_of_kin_coul (calibrated_ket_kinetic d M β)
    (calibrated_ket_coulomb d M β)
  obtain ⟨CH, hardy⟩ := calibrated_hardy_loss d M β
  obtain ⟨Cs, self⟩ := calibrated_self_energy Λ d
  obtain ⟨r, hr, c, hc, D, hD, bound⟩ := main M β hβ _ CH Cs _ energy hardy (self M β)
    (calibrated_entropy_loss_of_chart d M β _ energy.energy_finite (calibratedEntropyChart d M β))
  refine countExpMoment_of_radius hr hc hD ?_
  rintro l hl _ ⟨B, rfl⟩
  exact bound B

/-- The Gibbs states satisfy the three basic estimates. -/
theorem gibbs_basicEstimates {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    BasicEstimates (gibbsStates M β) where
  balance := by
    rintro l hl _ ⟨B, rfl⟩
    exact B.detailedBalance
  moment := gibbs_count_exp_moment M hβ
  field := gibbs_localFieldBound M hβ

end ThermalCrystals.Interacting
