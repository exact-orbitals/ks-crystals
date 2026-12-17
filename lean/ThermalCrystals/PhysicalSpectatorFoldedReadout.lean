import ThermalCrystals.GibbsLimitDensityReadouts
import ThermalCrystals.GibbsPrimitiveTranslation
import ThermalCrystals.SharedClampedCopies
import ThermalCrystals.ClampedChargePeriodicity

/-! # A single supercell mollifier reads the exact primitive physical measure

Periodizing a fixed physical probe on the primitive lattice sums its supercell
periodizations over the deck translations. In the original canonical trace all
these expectations coincide, including at degeneracies and in each spin sector.
-/
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary
open ClampedCopies
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

/-- Public copy of the file-private scaled smear of `GibbsLimitDensityReadouts`. -/
def floorScaledSmear {η : Phys → ℝ} (hη : FloorMollifier η) {r : ℝ} (hr : 0 < r) :
    NeutralSmear where
  profile := floorMollifierAt η r
  smooth := by
    have smoothScale : ContDiff ℝ ∞ (fun u : Phys => r⁻¹ • u) := by fun_prop
    exact contDiff_const.mul (hη.smooth.comp smoothScale)
  compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Phys) r) (by
    intro u hu
    have h := hη.supportAtScale hr 0
    have hm : -u ∈ Function.support (fun y => floorMollifierAt η r (0-y)) := by
      simpa only [Function.mem_support, zero_sub, neg_neg] using hu
    simpa using (ball_subset_closedBall (h hm)))
  nonneg := hη.nonnegAtScale hr
  radial := by
    intro u v e
    change (r^3)⁻¹ * η (r⁻¹ • u) = (r^3)⁻¹ * η (r⁻¹ • v)
    exact congrArg ((r^3)⁻¹ * ·) (hη.radial (r⁻¹ • u) (r⁻¹ • v) (by simp only [norm_smul,e]))
  mass := by simpa only [zero_sub,integral_neg_eq_self] using hη.massAtScale hr (0:Phys)


/-- The pointwise primitive copy sum of a periodized physical smear. -/
theorem primitive_smear_fold (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (η : NeutralSmear) (θ : Cell) :
    periodizedSmear Λ η.profile (l • θ) = ∑ j : Fin 3 → Fin l, periodizedSmear (Λ.supercell l hl) η.profile (θ-copyPoint l j) := by
  let L := Λ.supercell l hl
  let a : M.Site := Classical.choice M.nonemptySite
  let chart := UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)
  let v := fromCoord L (chart θ).val
  have base : toCell (toCoord L v) = θ := (congrArg toCell (toCoord_fromCoord L (chart θ).val)).trans (chart.symm_apply_apply θ)
  have image : toCell (toCoord L (v+M.site a)) = θ + toCell (toCoord L (M.site a)) := by
    rw [show toCoord L (v+M.site a) = toCoord L v + toCoord L (M.site a) from Matrix.mulVec_add _ _ _,← base]
    funext i
    exact AddCircle.coe_add 1 _ _
  have outer : toCell (toCoord Λ v) = l • θ := by
    have e := congrFun (primitive_lift_fold Λ l hl id) v
    change l • toCell (toCoord L v) = toCell (toCoord Λ v) at e
    rwa [base,eq_comm] at e
  have e := periodized_nuclear_site Λ M η l hl a (v+M.site a)
  simp only [add_sub_cancel_right,outer,nuclear_copy_point] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (periodizedSmear L η.profile)
  change toCell (toCoord L (v+M.site a)) - (toCell (toCoord L (M.site a))+copyPoint l j) = θ-copyPoint l j
  rw [image]
  abel

private theorem readout_fold (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {η : Phys → ℝ} (hη : FloorMollifier η)
    (x : Phys) {r : ℝ} (hr : 0 < r) (θ : Cell) :
    densityReadoutTest Λ hη x hr (l • θ) =
      ∑ j : Fin 3 → Fin l, densityReadoutTest (Λ.supercell l hl) hη x hr (θ+copyPoint l j) := by
  let L := Λ.supercell l hl
  let a := toCell (toCoord L x)
  have fold := congrFun (primitive_lift_fold Λ l hl id) x
  change l • a = toCell (toCoord Λ x) at fold
  change periodizedSmear Λ (floorMollifierAt η r) (toCell (toCoord Λ x)-l • θ) = _
  rw [← fold,← nsmul_sub]
  change periodizedSmear Λ (floorScaledSmear hη hr).profile (l • (a-θ)) = _
  rw [primitive_smear_fold M l hl (floorScaledSmear hη hr) (a-θ)]
  apply Finset.sum_congr rfl
  intro j _
  change periodizedSmear L _ (a-θ-copyPoint l j) = periodizedSmear L _ (a-(θ+copyPoint l j))
  rw [sub_add_eq_sub_sub]
  rfl

/-- The folded test is the local spin-summed count at a single lift of its center.
Both displayed measures retain their given physical normalizations. -/
theorem GibbsCell.mollifier_mass_on_supercell (B : GibbsCell M β l hl) {η : Phys → ℝ} (hη : FloorMollifier η)
    (x : Phys) {r : ℝ} (hr : 0 < r) :
    (∫ q, ∑ i : Fin (M.q*l^3), densityReadoutTest S hη x hr (q i).1 ∂B.configurationLaw) =
      ∫ θ, densityReadoutTest Λ hη x hr θ ∂B.primitiveMeasure := by
  let F := densityReadoutTest S hη x hr
  let μ := B.configurationLaw
  let N := M.q*l^3
  letI : IsProbabilityMeasure μ := B.probability
  have cont (i : Fin N) : Continuous (fun q : SectorConfig N => F (q i).1) :=
    F.continuous.comp (continuous_fst.comp (continuous_apply i))
  have int (i : Fin N) (t : Cell) : Integrable (fun q : SectorConfig N => F ((q i).1+t)) μ :=
    (F.continuous.comp ((continuous_fst.comp (continuous_apply i)).add continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have same (i : Fin N) (j : Fin 3 → Fin l) :
      (∫ q, F ((q i).1+copyPoint l j) ∂μ) = ∫ q, F (q i).1 ∂μ := by
    let t := copyPoint l j
    have mp := translateConfig_preserving (N:=N) S t
    change (∫ q, F ((translateConfig t q) i).1 ∂μ) = _
    rw [← integral_map mp.measurable.aemeasurable (cont i).aestronglyMeasurable,B.configurationLaw_primitive t (copy_mem l hl j)]
  rw [B.densityReadout_eq_tag_sum hη x hr]
  simp_rw [readout_fold M l hl hη x hr]
  rw [integral_finsetSum _ (fun i _ => (cont i).integrable_of_hasCompactSupport (.of_compactSpace _))]
  have row (i : Fin N) :
      (∫ q, ∑ j : Fin 3 → Fin l, F ((q i).1+copyPoint l j) ∂μ) =
        (l:ℝ)^3 * ∫ q, F (q i).1 ∂μ := by
    calc
      _ = ∑ j : Fin 3 → Fin l, ∫ q, F ((q i).1+copyPoint l j) ∂μ := integral_finsetSum _ (fun j _ => int i (copyPoint l j))
      _ = ∑ _ : Fin 3 → Fin l, ∫ q, F (q i).1 ∂μ := Finset.sum_congr rfl fun j _ => same i j
      _ = _ := by simp [nsmul_eq_mul]
  change _ = _ * ∑ i : Fin N, ∫ q, ∑ j : Fin 3 → Fin l, F ((q i).1+copyPoint l j) ∂μ
  simp_rw [row]
  rw [← Finset.mul_sum,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

end ThermalCrystals.PhysicalBoundary
