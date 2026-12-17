import ThermalCrystals.QuotientPhysicalMeasure
import ThermalCrystals.QuotientRegularityScale
import ThermalCrystals.Uniqueness.ZoneDensity
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Quantitative descent of a periodic physical representative through the
actual lattice. Shortest reduced displacements handle pairs across a cell seam. -/
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient
private def cellProjection (L : Lattice) : Phys →+ Cell where
  toFun := L.lift id
  map_zero' := by ext; simp [Lattice.lift,Matrix.mulVec,dotProduct]
  map_add' x y := by
    funext i
    change (((L.A⁻¹.mulVec ((fun j => x j)+(fun j => y j))) i : ℝ) : UnitAddCircle) = _
    rw [Matrix.mulVec_add]
    rfl

private def centeredCoord (z : UnitAddCircle) : ℝ := AddCircle.equivIoc 1 (-(1/2:ℝ)) z

private theorem centered_coord_coe (z : UnitAddCircle) : ((centeredCoord z : ℝ) : UnitAddCircle) = z :=
  AddCircle.coe_equivIoc

private theorem centered_coord_norm (z : UnitAddCircle) : |centeredCoord z| = ‖z‖ := by
  have h := (AddCircle.equivIoc 1 (-(1/2:ℝ)) z).property
  change -(1/2:ℝ) < centeredCoord z ∧ centeredCoord z ≤ -(1/2:ℝ)+1 at h
  have hb : |centeredCoord z| ≤ |(1:ℝ)| / 2 := by
    rw [abs_of_pos zero_lt_one,abs_le]
    exact ⟨h.1.le,by linarith [h.2]⟩
  exact ((AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr hb).symm.trans
    (congrArg norm (centered_coord_coe z))

/-- Operator norm for the map from reduced sup norm to physical Euclidean norm. -/
def directCoordNorm (L : Lattice) : ℝ :=
  ‖(((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap).comp
    (Matrix.toLin' L.A)).toContinuousLinearMap‖

private def sectionPoint (L : Lattice) (z : Cell) := fromCoord L (fun i => centeredCoord (z i))

private theorem proj_section (L : Lattice) (z : Cell) : cellProjection L (sectionPoint L z) = z := by
  funext i
  change ((toCoord L (fromCoord L _) i : ℝ) : UnitAddCircle) = z i
  rw [toCoord_fromCoord]; exact centered_coord_coe _

private theorem section_norm (L : Lattice) (z : Cell) : ‖sectionPoint L z‖ ≤ directCoordNorm L*‖z‖ := by
  let T := (((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap).comp
    (Matrix.toLin' L.A)).toContinuousLinearMap
  have h : ‖(fun i => centeredCoord (z i))‖ ≤ ‖z‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
    intro i
    rw [Real.norm_eq_abs,centered_coord_norm]
    exact norm_le_pi_norm z i
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg T))

private theorem lift_complex_ae (L : Lattice) {f h : Cell → ℂ} (hfh : f =ᵐ[μcell] h) :
    L.lift f =ᵐ[volume] L.lift h := by
  have hr := ae_lift_eq_of_ae L (hfh.fun_comp Complex.re)
  have hi := ae_lift_eq_of_ae L (hfh.fun_comp Complex.im)
  filter_upwards [hr,hi] with x hx hy
  exact Complex.ext hx hy

private theorem lift_ae_reflect (L : Lattice) {f u : Cell → ℂ} (hf : AEStronglyMeasurable f μcell)
    (hu : Continuous u) (he : L.lift f =ᵐ[volume] L.lift u) : f =ᵐ[μcell] u := by
  let F := hf.mk f
  have hf' : f =ᵐ[μcell] F := hf.ae_eq_mk
  apply hf'.trans
  have ha : L.lift F =ᵐ[volume] L.lift u := (lift_complex_ae L hf').symm.trans he
  apply (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos L))).mp
  rw [← map_lift_window L 0]
  apply (ae_map_iff (measurable_liftId L).aemeasurable (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable hu.measurable)).mpr
  exact ae_restrict_of_ae ha

/-- Descend an a.e. periodic physical representative onto the torus with its
sup product distance; neither the choice of cell origin nor an a.e. seam enters
the Hölder bound. -/
theorem descend_holder_lift (L : Lattice) {f : Cell → ℂ} (hf : AEStronglyMeasurable f μcell)
    {u : Phys → ℂ} (hu : Continuous u) (he : L.lift f =ᵐ[volume] u)
    {K α A : ℝ} (hK : 0 ≤ K) (ha : 0 < α) (hs : ∀ x, ‖u x‖ ≤ A)
    (hh : ∀ x y, ‖u x-u y‖ ≤ K*dist x y^α) :
    ∃ χ : Cell → ℂ, χ =ᵐ[μcell] f ∧ Continuous χ ∧ (∀ x, ‖χ x‖ ≤ A) ∧
      ∀ x y, ‖χ x-χ y‖ ≤ K*(directCoordNorm L)^α*dist x y^α := by
  have hi (x y : Phys) (h : cellProjection L x = cellProjection L y) : u x = u y := by
    let t := x-y
    have hzero : cellProjection L t = 0 := by dsimp [t]; rw [map_sub,h,sub_self]
    have ht : (fun z => u (z+t)) =ᵐ[volume] u := by
      filter_upwards [he,(measurePreserving_add_right volume t).quasiMeasurePreserving.ae he] with z hz hzt
      change f (cellProjection L (z+t)) = u (z+t) at hzt
      rw [map_add,hzero,add_zero] at hzt
      exact hzt.symm.trans hz
    have hfun := Measure.eq_of_ae_eq ht (hu.comp (continuous_id.add continuous_const)) hu
    have hy := congrFun hfun y
    simpa [t] using hy
  let χ (x : Cell) := u (sectionPoint L x)
  have eq (x : Phys) : χ (cellProjection L x) = u x := hi _ _ (proj_section L _)
  have hG (x y : Cell) : ‖χ x-χ y‖ ≤ K*(directCoordNorm L)^α*dist x y^α := by
    let a := sectionPoint L x
    let t := sectionPoint L (y-x)
    have hp : cellProjection L (a+t) = y := by
      rw [map_add,proj_section,proj_section]; abel
    have hy : χ y = u (a+t) := hp ▸ eq (a+t)
    rw [hy]
    have h := hh a (a+t)
    rw [dist_eq_norm,show a-(a+t) = -t by abel,norm_neg] at h
    have hn := section_norm L (y-x)
    rw [← dist_eq_norm,dist_comm y x] at hn
    exact h.trans (by
      rw [mul_assoc,← Real.mul_rpow (by exact norm_nonneg _) dist_nonneg]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hn ha.le) hK)
  have hc : Continuous χ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Continuous (fun y : Cell => (K*(directCoordNorm L)^α)*dist y x^α) :=
      continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_id.dist continuous_const))
    apply squeeze_zero (fun _ => dist_nonneg) (fun y => by simpa only [dist_eq_norm] using hG y x)
    simpa [dist_eq_norm,Real.zero_rpow ha.ne'] using ht.tendsto x
  have he' : L.lift f =ᵐ[volume] L.lift χ := he.mono fun x hx => hx.trans (eq x).symm
  exact ⟨χ,(lift_ae_reflect L hf hc he').symm,hc,fun x => hs _,hG⟩

end ThermalCrystals.Interior
