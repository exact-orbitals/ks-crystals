module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Scale-correct pole mass on translated balls and product charts -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground.AxisBootstrap

/-- Euclidean space of dimension k+2. -/
abbrev Dim (k : ℕ) := EuclideanSpace ℝ (Fin (k+2))

/-- The inverse radial distance in dimension k+2. -/
def pole (k : ℕ) (x : Dim k) : ℝ := ‖x‖⁻¹

/-- The volume of the Euclidean unit ball. -/
def unitVolume (k : ℕ) : ℝ := volume.real (ball (0 : Dim k) 1)
/-- The sum of the pole mass and volume of the unit ball. -/
def poleConstant (k : ℕ) : ℝ := (∫ x in ball (0 : Dim k) 1, pole k x) + unitVolume k

theorem pole_nonneg (k : ℕ) (x : Dim k) : 0≤pole k x := inv_nonneg.mpr (norm_nonneg _)

theorem pole_integrableOn (k : ℕ) (w : Dim k) (r : ℝ) : IntegrableOn (pole k) (ball w r) := by
  have hi (s : ℝ) : IntegrableOn (pole k) (ball 0 s) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp [Dim]) (by simp [Dim]; linarith [Nat.cast_nonneg (α := ℝ) k])
    · filter_upwards with x
      simp [pole,Real.rpow_neg_one]
    · exact measurable_norm.inv.aestronglyMeasurable
  apply (hi (r+‖w‖)).mono_set
  intro x hx
  rw [mem_ball_zero_iff]
  have hdist : ‖x-w‖ < r := by simpa [mem_ball,dist_eq_norm] using hx
  linarith [norm_le_norm_sub_add x w]

theorem unitVolume_scale (k : ℕ) (w : Dim k) {r : ℝ} (hr : 0<r) :
    volume.real (ball w r) = r^(k+2)*unitVolume k := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume w hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [unitVolume,measureReal_def,Dim]

private theorem pole_scale (k : ℕ) {r : ℝ} (hr : 0<r) :
    (∫ x in ball (0 : Dim k) r, pole k x) = r^(k+1) * ∫ x in ball (0 : Dim k) 1, pole k x := by
  have hs := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Dim k)) (pole k) (ball 0 1) hr
  rw [_root_.smul_ball hr.ne',Real.norm_of_nonneg hr.le,smul_zero,mul_one] at hs
  have e (x : Dim k) : pole k (r • x) = r⁻¹*pole k x := by
    simp [pole,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
  simp only [e,integral_const_mul,smul_eq_mul,Dim,finrank_euclideanSpace_fin] at hs
  change r⁻¹*(∫ x in ball (0 : Dim k) 1, pole k x) = (r^(k+2))⁻¹*(∫ x in ball (0 : Dim k) r, pole k x) at hs
  field_simp [hr.ne'] at hs
  rw [show r^(k+2)=r^(k+1)*r from pow_succ r (k+1)] at hs
  nlinarith

/-- The center is arbitrary. Splitting at the pole's own radius-r ball leaves a remainder
bounded by 1/r everywhere. This charges a single power of the spatial scale. -/
theorem translated_pole_mass (k : ℕ) (w : Dim k) {r : ℝ} (hr : 0<r) :
    (∫ x in ball w r, pole k x) ≤ poleConstant k * r^(k+1) := by
  let small := ball (0 : Dim k) r
  let f := small.indicator (pole k)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_ball).2 (pole_integrableOn k 0 r)
  have hfn (x : Dim k) : 0≤f x := indicator_nonneg (fun x _ => pole_nonneg k x) x
  have bd (x : Dim k) : pole k x ≤ f x + r⁻¹ := by
    by_cases hx : x ∈ small
    · simp [f,hx,hr.le]
    · have hnorm : r≤‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
      simpa only [f,indicator_of_notMem hx,zero_add,pole] using inv_anti₀ hr hnorm
  have hc : IntegrableOn (fun _ : Dim k => r⁻¹) (ball w r) := integrableOn_const measure_ball_lt_top.ne
  calc (∫ x in ball w r, pole k x) ≤ ∫ x in ball w r, f x + r⁻¹ :=
         integral_mono (pole_integrableOn k w r) (hf.integrableOn.add hc) bd
       _ = (∫ x in ball w r, f x) + volume.real (ball w r)*r⁻¹ := by rw [integral_add hf.integrableOn hc,setIntegral_const,smul_eq_mul]
       _ ≤ (∫ x, f x) + volume.real (ball w r)*r⁻¹ := add_le_add (setIntegral_le_integral hf (.of_forall hfn)) le_rfl
       _ = _ := by
         rw [integral_indicator measurableSet_ball,pole_scale k hr,unitVolume_scale k w hr,show r^(k+2)=r^(k+1)*r from pow_succ r (k+1)]
         unfold poleConstant
         field_simp [hr.ne']

end ThermalCrystals.Ground.AxisBootstrap
