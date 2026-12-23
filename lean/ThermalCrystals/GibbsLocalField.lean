module

public import ThermalCrystals.SmearRadius
public import ThermalCrystals.SlaterTrialEnergy
public import ThermalCrystals.GibbsKineticHeatTrace
public import ThermalCrystals.GibbsPrimitiveTranslation
public import ThermalCrystals.LocalFieldEnergy
public import ThermalCrystals.GibbsShortRangeLocalization

/-! # The expected field energy of the Gibbs states is bounded on every bounded set -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Interacting

/-- At a fixed temperature the expected field energy of the Gibbs states in every bounded set is
bounded uniformly in the supercell, for smears of arbitrarily small radius. -/
theorem gibbs_localFieldBound {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    LocalFieldBound (gibbsStates M β) := by
  intro d hd
  obtain ⟨δ,a,η,hη,hδ,sep,small,small'⟩ := exists_smear_radius Λ hd
  obtain ⟨G₁,h₁,_,_⟩ := periodicGreen_exists Λ
  obtain ⟨A,level⟩ := short_stability_of_green M η h₁ hη hδ sep small
  obtain ⟨K,trial⟩ := trial_partition M
  obtain ⟨C,_,heat⟩ := canonical_field_of_stability_trial Λ hβ (a:=1/2) (by norm_num)
  refine ⟨η,a,hη,small',fun O hO => uniformCollarEnergy_of_extensive ?_ η (C:=A+K+C) ?_ hO⟩
  · rintro l hl _ ⟨B,rfl⟩ t ht
    exact B.configurationLaw_primitive t ht
  · rintro l hl _ ⟨B,rfl⟩
    exact heat M l hl B η A K (level l hl β B) (trial l hl β hβ B)

end ThermalCrystals.Interacting
