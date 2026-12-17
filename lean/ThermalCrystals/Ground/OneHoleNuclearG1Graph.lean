import ThermalCrystals.Ground.FieldWeightedJetWeights
import ThermalCrystals.Ground.AuxiliaryHoleRemoval
import ThermalCrystals.Ground.OneHoleResidualAssembly
import ThermalCrystals.Ground.OneHoleNuclearChartMass

/-! # A uniform neutral packet graph -/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator Transport
open private greenLatticeVector_supercell from ThermalCrystals.Ground.TransportNuclearPotential

private theorem oneHoleNuclear_eventual_packet_injectivity (Λ : Lattice) (p : ℝ) :
    ∃ N : ℕ, ∀ l (hl : 1 ≤ l), N ≤ l → p < greenInjectivityRadius (Λ.supercell l hl) := by
  have hr := (greenInjectivityRadius_spec Λ).1
  obtain ⟨N, hN⟩ := exists_nat_gt (p / greenInjectivityRadius Λ)
  refine ⟨N, fun l hl hL => ?_⟩
  have hcast : (N : ℝ) ≤ l := by exact_mod_cast hL
  have hrad := (div_lt_iff₀ hr).1 (hN.trans_le hcast)
  obtain ⟨m, hm, hmin⟩ := (greenInjectivityRadius_spec (Λ.supercell l hl)).2.1
  rw [greenLatticeVector_supercell, norm_smul, Real.norm_natCast] at hmin
  have hn := (greenInjectivityRadius_spec Λ).2.2 m hm
  have hmono := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg l : 0 ≤ (l : ℝ))
  linarith only [hrad, hmono, hmin]

end ThermalCrystals.Ground
