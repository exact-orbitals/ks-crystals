import ThermalCrystals.GibbsFieldOfShortRange
import ThermalCrystals.PhysicalSmearChoice
import ThermalCrystals.GibbsShortRangeLocalization
import ThermalCrystals.ThermalGreenLocalInput

/-! # Extensive canonical mean kinetic energy on the actual spin sector -/
noncomputable section
open MeasureTheory
namespace ThermalCrystals.PhysicalBoundary

/-- The mean kinetic form in the true canonical mixture grows at most as
the physical volume at fixed positive temperature. This includes every
allowed spin trace and every common clamped energy shift. -/
theorem physical_mean_kinetic {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson) (hW : HarmonicWeylLaw)
    (shift : ∀ l : ℕ, 1 ≤ l → ℝ) : ∃ C : ℝ, ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      let w := fun j => canonicalGibbs B.levels j * B.levelKineticEnergy j
      Summable w ∧ (∑' j, w j) ≤ C*(l:ℝ)^3 := by
  obtain ⟨δ,a,η,hη,hδ,sep,small,narrow⟩ := physical_smear_geometry Λ (d:=1) one_pos
  obtain ⟨G,hG,_,_⟩ := periodicGreen_exists Λ
  obtain ⟨A,level⟩ := short_stability_of_green M η hG hη hδ sep small narrow
    hN hP (green_off_pole_of_weyl hW hP)
  obtain ⟨K,trial⟩ := physical_trial_partition M
  obtain ⟨U,_,heat⟩ := canonical_diagonal_kinetic_heat Λ (t:=β*(1/4)) (by positivity)
  refine ⟨4*(A+K+U/β),fun l hl B => ?_⟩
  let V := (l:ℝ)^3
  obtain ⟨sum,cap⟩ := heat M l hl β B
  have scale : β*((U/β)*V) = U*V := by field_simp
  have hs j := level l hl β B (shift l hl) j
  obtain ⟨hw,hbound⟩ := B.kinetic_bound_of_heat η (a:=1/4) (by norm_num) (shift l hl) (A*V) (K*V)
    ((U/β)*V) (by intro j; rw [show 2*(1/4:ℝ) = 1/2 by norm_num]; exact hs j)
    (trial l hl β hβ B (shift l hl)) (by simpa only [neg_mul] using sum)
    (by simpa only [scale,neg_mul] using cap)
  exact ⟨hw,hbound.trans_eq (by dsimp [V]; ring)⟩

end ThermalCrystals.PhysicalBoundary
