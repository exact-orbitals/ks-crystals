module

public import ThermalCrystals.GibbsLimitDensityAverages
public import ThermalCrystals.GibbsPrimitiveTranslation
public import ThermalCrystals.SpinDensity
public import ThermalCrystals.ClampedCopies
public import ThermalCrystals.ClampedChargePeriodicity

/-!
# The mean of a local function in the primitive cell and in the supercell

A function periodized over the primitive lattice is the sum of the translates of its periodization
over the lattice of the supercell. In the Gibbs state all these translates have the same mean. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Interacting
open ClampedCopies
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

/-- The periodization over the primitive lattice is the sum of the translates of the periodization
over the lattice of the supercell. -/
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

private theorem densityAverageTest_fold (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    (x : Phys) {r : ℝ} (hr : 0 < r) (θ : Cell) :
    densityAverageTest Λ hη x hr (l • θ) =
      ∑ j : Fin 3 → Fin l, densityAverageTest (Λ.supercell l hl) hη x hr (θ+copyPoint l j) := by
  let L := Λ.supercell l hl
  let a := toCell (toCoord L x)
  have fold := congrFun (primitive_lift_fold Λ l hl id) x
  change l • a = toCell (toCoord Λ x) at fold
  change periodizedSmear Λ (dilatedProfile η r) (toCell (toCoord Λ x)-l • θ) = _
  rw [← fold,← nsmul_sub]
  change periodizedSmear Λ (hη.dilate hr).toNeutral.profile (l • (a-θ)) = _
  rw [primitive_smear_fold M l hl (hη.dilate hr).toNeutral (a-θ)]
  apply Finset.sum_congr rfl
  intro j _
  change periodizedSmear L _ (a-θ-copyPoint l j) = periodizedSmear L _ (a-(θ+copyPoint l j))
  rw [sub_add_eq_sub_sub]
  rfl

/-- The folded law of the electrons with spin in `T`, tested near `x`, is their mean number
near a single lift of `x` to the supercell. -/
theorem GibbsCell.mollifier_mass_on_supercell (B : GibbsCell M β l hl) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    (x : Phys) {r : ℝ} (hr : 0 < r) (T : Finset (Fin 2)) :
    (∑ i : Fin (M.q*l^3), ∫ q in {q | (q i).2 ∈ T}, densityAverageTest S hη x hr (q i).1 ∂B.configurationLaw) =
      ∫ θ, densityAverageTest Λ hη x hr θ ∂B.spinMeasure T := by
  let F := densityAverageTest S hη x hr
  let μ := B.configurationLaw
  let N := M.q*l^3
  let : IsProbabilityMeasure μ := B.probability
  let A (i : Fin N) : Set (SectorConfig N) := {q | (q i).2 ∈ T}
  have cont (i : Fin N) : Continuous (fun q : SectorConfig N => F (q i).1) :=
    F.continuous.comp (continuous_fst.comp (continuous_apply i))
  have int (i : Fin N) (t : Cell) : Integrable (fun q : SectorConfig N => F ((q i).1+t)) (μ.restrict (A i)) :=
    (F.continuous.comp ((continuous_fst.comp (continuous_apply i)).add continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have same (i : Fin N) (j : Fin 3 → Fin l) :
      (∫ q in A i, F ((q i).1+copyPoint l j) ∂μ) = ∫ q in A i, F (q i).1 ∂μ := by
    let t := copyPoint l j
    have mp := translateConfig_preserving (N:=N) S t
    change (∫ q in translateConfig t ⁻¹' A i, F ((translateConfig t q) i).1 ∂μ) = _
    rw [← setIntegral_map (measurableSet_spin T i) (cont i).aestronglyMeasurable mp.measurable.aemeasurable,
      B.configurationLaw_primitive t (copy_mem l hl j)]
  rw [B.integral_spinMeasure]
  simp_rw [densityAverageTest_fold M l hl hη x hr]
  have row (i : Fin N) :
      (∫ q in A i, ∑ j : Fin 3 → Fin l, F ((q i).1+copyPoint l j) ∂μ) =
        (l:ℝ)^3 * ∫ q in A i, F (q i).1 ∂μ := by
    calc
      _ = ∑ j : Fin 3 → Fin l, ∫ q in A i, F ((q i).1+copyPoint l j) ∂μ := integral_finsetSum _ (fun j _ => int i (copyPoint l j))
      _ = ∑ _ : Fin 3 → Fin l, ∫ q in A i, F (q i).1 ∂μ := Finset.sum_congr rfl fun j _ => same i j
      _ = _ := by simp [nsmul_eq_mul]
  change _ = _ * ∑ i : Fin N, ∫ q in A i, ∑ j : Fin 3 → Fin l, F ((q i).1+copyPoint l j) ∂μ
  simp_rw [row]
  rw [← Finset.mul_sum,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

end ThermalCrystals.Interacting
