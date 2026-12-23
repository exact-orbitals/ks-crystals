module

public import ThermalCrystals.SlaterTrialEnergy
public import ThermalCrystals.GibbsKineticHeatTrace
public import ThermalCrystals.SmearRadius
public import ThermalCrystals.GibbsShortRangeLocalization
public import ThermalCrystals.GreenOffPole

/-! The expected kinetic energy of the Gibbs state is at most proportional to the volume. -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Interacting

/-- At fixed `β > 0` the expected kinetic energy is at most `C ℓ³`, with `C` independent of the
supercell. -/
theorem gibbs_mean_kinetic_le {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      let w := fun j => canonicalGibbs B.levels j * B.levelKineticEnergy j
      Summable w ∧ (∑' j, w j) ≤ C*(l:ℝ)^3 := by
  obtain ⟨δ,a,η,hη,hδ,sep,small,narrow⟩ := exists_smear_radius Λ (d:=1) one_pos
  obtain ⟨G,hG,_,_⟩ := periodicGreen_exists Λ
  obtain ⟨A,level⟩ := short_stability_of_green M η hG hη hδ sep small
  obtain ⟨K,trial⟩ := trial_partition M
  obtain ⟨U,_,heat⟩ := canonical_diagonal_kinetic_heat Λ (t:=β*(1/4)) (by positivity)
  refine ⟨4*(A+K+U/β),fun l hl B => ?_⟩
  let V := (l:ℝ)^3
  obtain ⟨sum,cap⟩ := heat M l hl β B
  have scale : β*((U/β)*V) = U*V := by field_simp
  obtain ⟨hw,hbound⟩ := B.kinetic_bound_of_heat η (a:=1/4) (by norm_num) (A*V) (K*V)
    ((U/β)*V) (by intro j; rw [show 2*(1/4:ℝ) = 1/2 by norm_num]; exact level l hl β B j)
    (trial l hl β hβ B) (by simpa only [neg_mul] using sum)
    (by simpa only [scale,neg_mul] using cap)
  exact ⟨hw,hbound.trans_eq (by dsimp [V]; ring)⟩

end ThermalCrystals.Interacting
