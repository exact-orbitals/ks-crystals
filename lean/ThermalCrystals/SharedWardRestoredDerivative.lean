import ThermalCrystals.SharedWardGibbsLongField
import ThermalCrystals.NeutralFieldMove
import ThermalCrystals.GibbsShortRangeStability

/-! Exact sign and normalization of the doubly smeared neutral force in a physical chart. -/
noncomputable section
open MeasureTheory Set
open scoped Convolution ContDiff
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

private theorem phys_surj (S : Lattice) : Function.Surjective (fun x => toCell (toCoord S x)) := by
  intro y
  obtain ⟨a,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)))).surjective y
  exact ⟨fromCoord S a,congrArg toCell (toCoord_fromCoord S a)⟩

private theorem red_sub (S : Lattice) (x y : Phys) :
    toCell (toCoord S (x-y)) = toCell (toCoord S x) - toCell (toCoord S y) := by
  rw [show toCoord S (x-y) = _ from Matrix.mulVec_sub _ _ _]
  rfl

/-- The second physical smearing of a translated unit source is exactly the
symmetric two-body kernel used by the Green splitting theorem. -/
theorem second_smear_single (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (q : Cell) :
    (∫ r : Phys, η.profile r * smearedPotential S G η [(1,0)] (q-toCell (toCoord S r))) =
      symmetricSmearPair S G η q := by
  obtain ⟨v,rfl⟩ := phys_surj S q
  rw [symmetricSmearPair_at_physical S hG η]
  have h := singleton_chart_probe S hG η 0 v
  simp only [sub_zero] at h
  rw [← h,← integral_sub_left_eq_self (fun r : Phys => η.profile r * smearedPotential S G η [(1,0)]
    (toCell (toCoord S v)-toCell (toCoord S r))) volume v]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  dsimp only
  rw [red_sub,sub_sub_cancel,show v-r = -(r-v) by abel,η.even]
  rfl

/-- Pointwise superposition of twice-smeared signed sources, with the original
charge list and ordinary physical smear mass. -/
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

/-- The signed vector estimated by the actual unweighted Gibbs field energy is
the negative chart gradient of its twice-smeared neutral potential. -/
theorem GibbsCell.restoredFieldMark_eq_neg_gradient (B : GibbsCell M β l hl) (η : NeutralSmear)
    (i : Fin N) (x : SectorConfig N) (a : Fin 3 → ℝ) (tag : (x i).1 = toCell a) :
    let P := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fullSmearChart B η x a
    B.restoredFieldMark η i x = -gradient P 0 := by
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

end ThermalCrystals.PhysicalBoundary
