import ThermalCrystals.KatoLp
import ThermalCrystals.BoundaryReadout
import Common.Analysis.RegSet

/-! # The critical Coulomb pole in physical volume -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

/-- The Coulomb pole has the sharp cubic distribution constant on physical
space, hence on any restricted ball. The value assigned at the pole is zero. -/
theorem coulomb_weak_tail {Z t : ℝ} (hZ : 0 < Z) (ht : 0 < t) :
    t^3 * volume.real {x : Phys | t < |Z / ‖x‖|} ≤ (Real.pi * 4 / 3) * Z^3 := by
  have sub : {x : Phys | t < |Z / ‖x‖|} ⊆ Metric.ball 0 (Z/t) := by
    intro x hx
    change t < |Z / ‖x‖| at hx
    rw [abs_of_nonneg (div_nonneg hZ.le (norm_nonneg _))] at hx
    by_cases hz : x = 0
    · simp [hz] at hx; linarith
    · rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ ht]
      linarith [(lt_div_iff₀ (norm_pos_iff.mpr hz)).mp hx]
  have h := measureReal_mono (μ := volume) sub measure_ball_lt_top.ne
  have ball : volume.real (Metric.ball (0 : Phys) (Z/t)) = (Z/t)^3*(Real.pi*4/3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (div_pos hZ ht).le, ENNReal.toReal_ofReal (by positivity)]
  rw [ball] at h
  calc
    _ ≤ t^3 * ((Z/t)^3 * (Real.pi*4/3)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- A nonzero charge plus any strong cubic local remainder fails strong L³
on every physical ball centered at its pole. -/
theorem coulomb_not_cubic {Z r : ℝ} (hZ : Z ≠ 0) (hr : 0 < r) {V : Phys → ℝ}
    (hrem : MemLp (fun x => V x - Z / ‖x‖) 3 (volume.restrict (Metric.ball 0 r))) :
    ¬ MemLp V 3 (volume.restrict (Metric.ball 0 r)) := by
  intro hV
  have hp : MemLp (fun x : Phys => ‖x‖⁻¹) 3 (volume.restrict (Metric.ball 0 r)) := by
    apply ((hV.sub hrem).const_mul Z⁻¹).ae_eq
    apply ae_of_all
    intro x
    change Z⁻¹ * (V x - (V x - Z / ‖x‖)) = ‖x‖⁻¹
    rw [sub_sub_cancel, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hZ, one_mul]
  have hpow := (integrable_norm_rpow_iff hp.aestronglyMeasurable (by norm_num) (by norm_num)).mpr hp
  apply CoulombSystems.not_integrableOn_norm_neg_three_ball hr
  change Integrable (fun x : Phys => ‖x‖ ^ (-3 : ℝ)) (volume.restrict (Metric.ball 0 r))
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.rpow_ofNat,
    Real.rpow_neg (norm_nonneg _), inv_pow] using hpow

/-- Cubic integrability on the reduced torus transfers to physical balls
of radius at most one, including for merely almost-everywhere representatives. -/
theorem lift_cubic_on_ball (Λ : Lattice) {v : Cell → ℝ} (hv : MemLp v 3 μcell)
    (x : Phys) {r : ℝ} (hr : r ≤ 1) :
    MemLp (Λ.lift v) 3 (volume.restrict (Metric.ball x r)) := by
  let f := hv.aestronglyMeasurable.mk v
  have hf : Measurable f := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : v =ᵐ[μcell] f := hv.aestronglyMeasurable.ae_eq_mk
  suffices h : MemLp (Λ.lift f) 3 (volume.restrict (Metric.ball x r)) from
    h.ae_eq (ae_restrict_of_ae (ae_lift_eq_of_ae Λ he.symm))
  have hm : Measurable (Λ.lift f) := hf.comp (measurable_liftId Λ)
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hm.aestronglyMeasurable).2
  have bound := setLIntegral_lift_ball_le Λ (x := x) hr
    (F := fun θ => ‖f θ‖ₑ ^ (3 : ℝ≥0∞).toReal) (hf.eNorm.pow_const _)
  exact bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) (hv.ae_eq he).eLpNorm_lt_top))

/-- It suffices to identify the local Ewald expansion up to a strong cubic
remainder at the origin. The full potential then fails the cell L³ test. -/
theorem cell_not_cubic_of_coulomb_expansion (Λ : Lattice) {V : Cell → ℝ}
    {Z r : ℝ} (hZ : Z ≠ 0) (hr : 0 < r) (hr' : r ≤ 1)
    (hrem : MemLp (fun x => Λ.lift V x - Z / ‖x‖) 3 (volume.restrict (Metric.ball 0 r))) :
    ¬ MemLp V 3 μcell :=
  fun hv => coulomb_not_cubic hZ hr hrem (lift_cubic_on_ball Λ hv 0 hr')

end ThermalCrystals.PhysicalBoundary
