module

public import ThermalCrystals.GreenSmearing
public import ThermalCrystals.GibbsShortRangeStability

/-! # The potential of a charge smeared twice -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal Convolution
namespace ThermalCrystals.Interacting
/-- The convolution of the charge density `η` with itself. -/
def doubleSmearProfile (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile) : NeutralSmear :=
  (greenDoubleSmear_data hr).toNeutral

/-- The Coulomb energy of two smeared charges is the potential of one charge smeared twice. -/
theorem double_smear_potential (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile) :
    smearedPotential S G (doubleSmearProfile η hr) [(1,0)] = symmetricSmearPair S G η := by
  let ρ := doubleSmearProfile η hr
  funext q
  rw [symmetricSmearPair_eq_pair S hG]
  change smearedPotential S G ρ [(1,0)] q = ∫ u, ρ.profile u * G (q-toCell (toCoord S u))
  rw [periodized_probe_pair S ρ (F:=fun θ => G (q-θ)) (hG.1.comp_sub_left q)]
  have form : smearedPotential S G ρ [(1,0)] q =
      ∫ θ, G θ * periodizedSmear S ρ.profile (q-θ) ∂cellMeasure S := by
    simp [smearedPotential,smearedCharge]
  rw [form,cellMeasure,integral_smul_measure,integral_smul_measure]
  congr 1
  rw [← integral_sub_left_eq_self (fun θ => G θ * periodizedSmear S ρ.profile (q-θ)) μcell q]
  simp only [sub_sub_cancel,mul_comm]

end ThermalCrystals.Interacting
