module

public import ThermalCrystals.ForceBalanceGibbsLongField
public import ThermalCrystals.NeutralFieldMove
public import ThermalCrystals.GibbsShortRangeStability
public import ThermalCrystals.CellCoordinates

/-! # The long-range force is minus the gradient of the potential of all charges -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped Convolution ContDiff
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

/-- Smearing the potential of a smeared unit charge once more gives the smeared pair interaction.
-/
theorem second_smear_single (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (q : Cell) :
    (∫ r : Phys, η.profile r * smearedPotential S G η [(1,0)] (q-toCell (toCoord S r))) =
      symmetricSmearPair S G η q := by
  obtain ⟨v,rfl⟩ := toCell_toCoord_surjective S q
  rw [symmetricSmearPair_at S hG η]
  have h := singleton_chart_probe S hG η 0 v
  simp only [sub_zero] at h
  rw [← h,← integral_sub_left_eq_self (fun r : Phys => η.profile r * smearedPotential S G η [(1,0)]
    (toCell (toCoord S v)-toCell (toCoord S r))) volume v]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only
  rw [toCell_toCoord_sub,sub_sub_cancel,show v-r = -(r-v) by abel,η.even]
  rfl

/-- The same for a finite sum of charges. -/
theorem second_smear_sources (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (q : Cell) :
    (∫ r : Phys, η.profile r * smearedPotential S G η X (q-toCell (toCoord S r))) =
      (X.map fun c => c.1*symmetricSmearPair S G η (q-c.2)).sum := by
  let k := smearedPotential S G η [(1,0)]
  let R := fun r => toCell (toCoord S r)
  have cR : Continuous R := (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
    ((Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
  have ck : Continuous k := continuous_of_isSmoothCell (smearedPotential_contDiff S hG η _)
  have one (c : ℝ × Cell) : Integrable (fun r => η.profile r * (c.1 * k (q-R r-c.2))) :=
    (η.smooth.continuous.mul (continuous_const.mul (ck.comp ((continuous_const.sub cR).sub continuous_const)))).integrable_of_hasCompactSupport η.compact.mul_right
  have all (Y : List (ℝ × Cell)) : Integrable (fun r => η.profile r * (Y.map fun c => c.1*k (q-R r-c.2)).sum) := by
    induction Y with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      exact (one c).add ih
  simp_rw [smearedPotential_sources S hG η X]
  induction X with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [integral_add (one c) (all cs),ih]
    congr 1
    rw [← second_smear_single S hG η,← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro r
    change η.profile r * (c.1 * k (q-toCell (toCoord S r)-c.2)) = _
    rw [show q-toCell (toCoord S r)-c.2 = q-c.2-toCell (toCoord S r) by abel]
    ring

/-- The long-range force on an electron is minus the gradient of the potential of all charges,
smeared twice. -/
theorem GibbsCell.restoredForce_eq_neg_gradient (B : GibbsCell M β l hl) (η : NeutralSmear)
    (i : Fin N) (x : SectorConfig N) (a : Fin 3 → ℝ) (tag : (x i).1 = toCell a) :
    let P := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fullSmearChart B η x a
    B.restoredForce η i x = -gradient P 0 := by
  intro P
  let S := Λ.supercell l hl
  let φ := fullSmearChart B η x a
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hφ : ContDiff ℝ 1 φ := ((smearedPotential_contDiff S B.green_eq η _).comp (contDiff_const.add T.contDiff)).of_le (by simp)
  have h := hasFDerivAt_neutral_smear η.smooth.continuous η.compact hφ (0:Phys)
  let L := (InnerProductSpace.toDual ℝ Phys).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have int : Integrable (fun r => η.profile r • fderiv ℝ φ (0-r)) :=
    (η.smooth.continuous.smul ((hφ.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport η.compact.smul_right
  change _ = -(L (fderiv ℝ P 0))
  rw [h.fderiv,← L.integral_comp_comm int,← integral_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only
  rw [map_smulₛₗ,show L (fderiv ℝ φ (0-r)) = gradient φ (0-r) from rfl,fullSmearChart_field]
  simp only [smul_neg,neg_neg]
  congr 2
  rw [tag,zero_sub,show toCoord S (-r) = -toCoord S r from Matrix.mulVec_neg _ _]
  rfl

end ThermalCrystals.Interacting
