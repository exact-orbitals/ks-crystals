import ThermalCrystals.Ground.TwoHoleFieldRestoration
import ThermalCrystals.Ground.TwoHoleCountMoments
import ThermalCrystals.Ground.GroundFieldBudget
import ThermalCrystals.ClampedChargePeriodicity

/-! # The masked physical field and the two removed electron charges -/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal Convolution ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private continuous_electron_field field_cons from ThermalCrystals.GibbsFieldProfile
open private single_field from ThermalCrystals.Ground.TwoHoleAmplitudeField

/-- On the observation patch the regular ionic field is the clamped smeared field with the
own smeared pole replaced by its Ewald regular part. For a non-nuclear centre take charge zero. -/
def twoHoleRestoredIonic {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (η : NeutralSmear) (y : Phys) (Z : ℝ) (t : Phys) : Phys :=
  let S := Λ.supercell l hl
  neutralField S G η (clampedCharges M l hl) (greenProjection S t) +
    Z • gradient (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile) (t-y)

/-- The restored ion field is smooth on the entire physical chart. -/
theorem twoHoleRestoredIonic_smooth {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (η : NeutralSmear)
    {r : ℝ} (hη : GreenSmear r η.profile) (y : Phys) (Z : ℝ) :
    ContDiff ℝ ∞ (twoHoleRestoredIonic M l hl G η y Z) := by
  let S := Λ.supercell l hl
  let F := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile
  have smooth : ContDiff ℝ ∞ (gradient F) :=
    (InnerProductSpace.toDual ℝ Phys).symm.contDiff.comp
      ((bare_smear_smooth hη).fderiv_right (m := ∞) (by simp))
  have hh : ContDiff ℝ ∞ (fun x : Phys => x - y) := contDiff_id.sub contDiff_const
  have hZ : ContDiff ℝ ∞ (fun _ : Phys => Z) := contDiff_const
  exact (twoHole_smearField_smooth S hG η (clampedCharges M l hl)).add (hZ.smul (smooth.comp hh))

end ThermalCrystals.Ground
