import ThermalCrystals.SharedWardDoubleSmear
import ThermalCrystals.SharedWardSmoothField
import ThermalCrystals.ClampedCoulombEnergy
import ThermalCrystals.BoundaryReadout

/-! Twice-smoothed nuclear forces for the full neutral-field restoration
are a single bounded primitive field for all supercell sizes. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary

/-- The full clamped double-smear multiplier equals the smooth charge potential. -/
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

/-- All copies of the doubly smoothed nuclear multiplier fold exactly,
including its zero mode. The statement holds pointwise. -/
theorem smooth_nuclear_fold {L : Lattice} (M : NeutralMotif L) {l : ℕ} (hl : 1 ≤ l)
    {G H : Cell → ℝ} (hG : IsPeriodicGreen (L.supercell l hl) G) (hH : IsPeriodicGreen L H)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) :
    shortNuclearPotential M hl (symmetricSmearPair (L.supercell l hl) G η) =
      fun θ => nuclear L M (symmetricSmearPair L H η) (l • θ) := by
  rw [smooth_clamped_sum M hl hG η hη,smooth_motif_sum M hH η hη]
  exact clamped_potential_fold M _ l hl hG hH

/-- The *positive* gradient of the nuclear multiplier. The electrostatic
field in the original Poisson convention is its negative. -/
def smoothNuclearGradient {L : Lattice} (M : NeutralMotif L) (H : Cell → ℝ)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) : Cell → Phys :=
  fun θ => -neutralField L H (doubleSmearProfile η hη) (motifCharges M) θ

theorem continuous_smoothNuclearGradient {L : Lattice} (M : NeutralMotif L) {H : Cell → ℝ}
    (hH : IsPeriodicGreen L H) (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) :
    Continuous (smoothNuclearGradient M H η hη) :=
  (neutralField_continuous L hH (doubleSmearProfile η hη) (motifCharges M)).neg

/-- The physical derivative of the actual smooth supercell nuclear term
is evaluated at the folded position. There is no supercell dilation factor
in a physical Cartesian derivative. -/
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

end ThermalCrystals.PhysicalBoundary
