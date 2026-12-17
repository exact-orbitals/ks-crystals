import ThermalCrystals.SharedTaggedHessianCost
import ThermalCrystals.SmoothGateKinetic
import ThermalCrystals.PhysicalSpectatorLocalDonorRows
import ThermalCrystals.GibbsFermionMembership

/-! The intensive Cartesian Hessian cost reduces exactly to one physical
tag, with the original fixed motif charge and Gibbs probability. No
translation covariance of partial Gibbs columns is needed. -/
noncomputable section
namespace ThermalCrystals.PhysicalSpectator

theorem tagged_second_norm_eq (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (alt : u∈FermionSpace S N) (i j : Fin N) (a : Fin 3) :
    ‖WardPilot.second S u i a‖^2 = ‖WardPilot.second S u j a‖^2 := by
  let w (p : DonorIndex) := (S.momentum 0 p.2 a)^4
  have eqn (i) : ‖WardPilot.second S u i a‖^2 = tagFourierMean S u w i := by
    rw [←(donor_coeff_mass (WardPilot.second S u i a)).tsum_eq]
    apply tsum_congr
    intro p
    rw [GateKinetic.second_coefficient S u hu]
    simp only [w,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  exact (eqn i).trans ((tagFourierMean_eq S u alt w i j).trans (eqn j).symm)

end ThermalCrystals.PhysicalSpectator
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

end ThermalCrystals.PhysicalBoundary
