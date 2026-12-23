module

public import ThermalCrystals.ForceBalanceDoubleSmear
public import ThermalCrystals.ForceBalanceSmoothField
public import ThermalCrystals.ClampedCoulombEnergy
public import ThermalCrystals.NuclearPotential

/-! # The smooth nuclear potential of the supercell

The potential of the nuclei smeared twice has the period of the unit cell, and its gradient is
bounded uniformly in the supercell. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Interacting

/-- The nuclear potential with the smeared kernel is the potential of the smeared nuclear
charges. -/
theorem smooth_clamped_sum {L : Lattice} (M : NeutralMotif L) {l : ℕ} (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (L.supercell l hl) G) (η : NeutralSmear)
    {a : ℝ} (hη : GreenSmear a η.profile) :
    let S := L.supercell l hl
    shortNuclearPotential M hl (symmetricSmearPair S G η) =
      smearedPotential S G (doubleSmearProfile η hη) (clampedCharges M l hl) := by
  classical
  let _ := M.fintypeSite
  intro S
  funext y
  rw [smearedPotential_sources S hG, double_smear_potential S hG η hη]
  simp only [shortNuclearPotential,clampedCharges,List.map_map,Function.comp_def,Finset.sum_map_toList,
    Fintype.sum_prod_type]

private theorem smooth_motif_sum {L : Lattice} (M : NeutralMotif L) {H : Cell → ℝ}
    (hH : IsPeriodicGreen L H) (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) :
    nuclear L M (symmetricSmearPair L H η) = smearedPotential L H (doubleSmearProfile η hη) (motifCharges M) := by
  classical
  let _ := M.fintypeSite
  funext y
  rw [smearedPotential_sources L hH, double_smear_potential L hH η hη]
  simp only [nuclear,motifCharges,List.map_map,Function.comp_def,Finset.sum_map_toList]

/-- The smooth nuclear potential of the supercell is that of the unit cell, at every point. -/
theorem smooth_nuclear_fold {L : Lattice} (M : NeutralMotif L) {l : ℕ} (hl : 1 ≤ l)
    {G H : Cell → ℝ} (hG : IsPeriodicGreen (L.supercell l hl) G) (hH : IsPeriodicGreen L H)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) :
    shortNuclearPotential M hl (symmetricSmearPair (L.supercell l hl) G η) =
      fun θ => nuclear L M (symmetricSmearPair L H η) (l • θ) := by
  rw [smooth_clamped_sum M hl hG η hη,smooth_motif_sum M hH η hη]
  exact clamped_potential_fold M _ l hl hG hH

/-- The gradient of the smooth nuclear potential of the unit cell. It is minus the electric field
of the smeared nuclear charges. -/
def smoothNuclearGradient {L : Lattice} (M : NeutralMotif L) (H : Cell → ℝ)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) : Cell → Phys :=
  fun θ => -neutralField L H (doubleSmearProfile η hη) (motifCharges M) θ

theorem continuous_smoothNuclearGradient {L : Lattice} (M : NeutralMotif L) {H : Cell → ℝ}
    (hH : IsPeriodicGreen L H) (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) :
    Continuous (smoothNuclearGradient M H η hη) :=
  (neutralField_continuous L hH (doubleSmearProfile η hη) (motifCharges M)).neg

/-- The gradient of the smooth nuclear potential of the supercell is that of the unit cell. -/
theorem smooth_nuclear_gradient_fold {L : Lattice} (M : NeutralMotif L) {l : ℕ} (hl : 1 ≤ l)
    {G H : Cell → ℝ} (hG : IsPeriodicGreen (L.supercell l hl) G) (hH : IsPeriodicGreen L H)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) (v : Phys) :
    let S := L.supercell l hl
    gradient (S.lift (shortNuclearPotential M hl (symmetricSmearPair S G η))) v =
      smoothNuclearGradient M H η hη (l • toCell (toCoord S v)) := by
  intro S
  rw [smooth_nuclear_fold M hl hG hH η hη,primitive_lift_fold,smooth_motif_sum M hH η hη]
  have eqn := smeared_chart_gradient L hH (doubleSmearProfile η hη) (motifCharges M) 0 v
  have point : l • toCell (toCoord S v) = toCell (toCoord L v) :=
    congrFun (primitive_lift_fold L l hl (id : Cell → Cell)) v
  rw [point]
  let P := smearedPotential L H (doubleSmearProfile η hη) (motifCharges M)
  have hp : L.lift P = fun r => P (toCell (toCoord L r)) := rfl
  change gradient (L.lift P) v = -neutralField L H _ _ (toCell (toCoord L v))
  rw [hp]
  simpa only [zero_add, P] using eqn

end ThermalCrystals.Interacting
