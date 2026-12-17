import ThermalCrystals.Ground.GenericAngularTransverseMask
import ThermalCrystals.Ground.GenericAngularPhysicalDrift

/-! # The physical unit radial velocity in the transverse chart -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "volY" => (volume : Measure Phys)
local notation "H" => Lp K 2 volY

/-- Cartesian component of the unit direction from the second physical centre,
with value zero at the centre itself. -/
def radialComponent (o : Phys) (i : Fin 3) (y : Phys) : ℝ := (y-o) i / ‖y-o‖

theorem radialComponent_memLp (o : Phys) (i : Fin 3) : MemLp (radialComponent o i) ∞ volY := by
  have c : Continuous (fun y : Phys => y-o) := continuous_id.sub continuous_const
  apply memLp_top_of_bound ((((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.comp c).measurable.div
    c.norm.measurable).aestronglyMeasurable) 1
  apply Filter.Eventually.of_forall
  intro y
  change ‖(y-o) i / ‖y-o‖‖ ≤ 1
  rw [Real.norm_eq_abs,abs_div,abs_norm]
  by_cases h : y-o=0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le (y-o) i)

/-- Contraction of the three original transverse components against the physical
unit radial direction in the kinetic space. -/
def radialVelocity (o : Phys) : (Fin 3 → H) →L[ℂ] H :=
  ∑ i : Fin 3, (observe (ContinuousLinearMap.id ℂ K) (radialComponent o i) (radialComponent_memLp o i)).comp
    (ContinuousLinearMap.proj i)

omit [CompleteSpace K] in
theorem radialVelocity_ae (o : Phys) (d : Fin 3 → H) :
    ⇑(radialVelocity o d) =ᵐ[volY] fun y => ∑ i, radialComponent o i y • d i y := by
  simp only [radialVelocity,sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => observe_ae _ _ _ _)

omit [CompleteSpace K] in
private theorem norm_sq_Lp (v : H) : ‖v‖^2=∫ y, ‖v y‖^2 := by
  rw [←@inner_self_eq_norm_sq ℂ _ _ _ _ v,L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)]
  exact integral_congr_ae (.of_forall fun y => @inner_self_eq_norm_sq ℂ _ _ _ _ (v y))

omit [CompleteSpace K] in
theorem radialVelocity_contract (o : Phys) (d : Fin 3 → H) :
    ‖radialVelocity o d‖^2 ≤ ∑ i, ‖d i‖^2 := by
  simp_rw [norm_sq_Lp]
  have intg (v : H) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  rw [←integral_finsetSum _ (fun i _ => intg (d i))]
  apply integral_mono_ae (intg _) (integrable_finsetSum _ (fun i _ => intg (d i)))
  filter_upwards [radialVelocity_ae o d,(volume : Measure Phys).ae_ne o] with y e near
  rw [e]
  have h := radial_rotation_energy_pointwise (fun i _ => d i y) (sub_ne_zero.mpr near)
  change ‖∑ i, radialComponent o i y • d i y‖^2 + _ = _ at h
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans_eq h

variable {F Q : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- This supplies the exact velocity required by the chart for any mask whose
physical kinetic action is a cutoff times a fixed spectator operator. -/
def velocityOfAction {G : AngularChartDomain F Q H 3} (J : G.Mask)
    (o : Phys) (T : K →L[ℂ] K) (f : Phys → ℝ) (action : ∀ u : H,
      ⇑(J.value u) =ᵐ[volY] fun y => f y • T (u y)) : J.Velocity where
  row := radialVelocity o
  contract := radialVelocity_contract o
  commute d := by
    apply Lp.ext
    filter_upwards [radialVelocity_ae o (fun i => J.value (d i)),action (radialVelocity o d),
      radialVelocity_ae o d,ae_all_iff.mpr (fun i => action (d i))] with y e h v j
    rw [e,h,v,map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [j,T.map_smul_of_tower,smul_comm]

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
