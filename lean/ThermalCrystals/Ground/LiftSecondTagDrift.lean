import ThermalCrystals.Ground.LiftSecondTagHardy

/-! # The first and second physical second-tag drift commutators as form fluxes -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

open private coeff_measurable from ThermalCrystals.Ground.LiftDriftSubcritical

private def coeff (ζ : ℝ) (j : Fin 3) (a : List (Fin 3)) (y : Space 3) :=
  hardyCartesianDerivative (liftDriftComponent ζ j) a y * ‖y‖^a.length

private theorem coeff_bound (ζ : ℝ) (j : Fin 3) (a : List (Fin 3)) :
    ∀ᵐ y : Space 3 ∂volume, ‖coeff ζ j a y‖ ≤ liftDriftConstant ζ j a := by
  filter_upwards [volume.ae_ne (0 : Space 3)] with y hy
  have h := (liftDriftComponent_derivative_bound ζ j a).choose_spec.2 y hy
  simp only [coeff,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg y) a.length)]
  calc _ ≤ (liftDriftConstant ζ j a * ‖y‖⁻¹^a.length) * ‖y‖^a.length :=
        mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg y) _)
       _ = _ := by rw [mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hy)),mul_one]

private theorem coeff_mem (ζ : ℝ) (j : Fin 3) (a : List (Fin 3)) : MemLp (coeff ζ j a) ∞ volume :=
  memLp_top_of_bound ((coeff_measurable ζ j a (by decide)).mul (continuous_norm.pow _).aestronglyMeasurable)
    (liftDriftConstant ζ j a) (coeff_bound ζ j a)

/-- The bounded part of the signed coefficient after extracting each inverse
radius. Its norm is independent of the physical column or ensemble. -/
def secondTagDriftMap (ζ : ℝ) (j : Fin 3) (a : List (Fin 3)) : Column 3 H →L[ℝ] Column 3 H :=
  (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).holderL volume ∞ 2 2 ((coeff_mem ζ j a).toLp _)

omit [CompleteSpace H] in
theorem secondTagDriftMap_ae (ζ : ℝ) (j : Fin 3) (a : List (Fin 3)) (v : Column 3 H) :
    ⇑(secondTagDriftMap ζ j a v) =ᵐ[volume] fun y =>
      (hardyCartesianDerivative (liftDriftComponent ζ j) a y * ‖y‖^a.length) • v y := by
  have z := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).coeFn_holder (r := 2) ((coeff_mem ζ j a).toLp _) v
  filter_upwards [z,(coeff_mem ζ j a).coeFn_toLp] with y he hc
  exact he.trans (congrArg (fun c : ℝ => c • v y) hc)

theorem secondTagDriftMap_norm (ζ : ℝ) (j : Fin 3) (a : List (Fin 3)) :
    ‖secondTagDriftMap (H := H) ζ j a‖ ≤ liftDriftConstant ζ j a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (liftDriftComponent_derivative_bound ζ j a).choose_spec.1
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [secondTagDriftMap_ae ζ j a v,coeff_bound ζ j a] with y hy hu
  rw [hy,norm_smul]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end ThermalCrystals.Ground.LiftRegularity
