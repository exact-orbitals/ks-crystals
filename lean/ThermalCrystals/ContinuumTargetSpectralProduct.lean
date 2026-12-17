import ThermalCrystals.ContinuumTargetSpectralFourier
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.Holder

/-! Squared spatial derivatives in cell L², with the same finite Fourier
modes and the exact Lebesgue exponents needed by the thermal kinetic field. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "X" => Lp ℂ 4 μcell
local notation "V" => Lp ℝ 2 μcell
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add,ENNReal.toReal_inv]

/-- Pointwise real inner product of two complex L⁴ sections. -/
def gradientPair : X →L[ℝ] X →L[ℝ] V := (innerSL ℝ (E:=ℂ)).holderL μcell 4 4 2

theorem gradientPair_square_ae (u : X) :
    (gradientPair u u : Cell → ℝ) =ᵐ[μcell] fun x => ‖u x‖^2 := by
  have h := (innerSL ℝ (E:=ℂ)).coeFn_holder (r:=2) u u
  filter_upwards [h] with x hx
  exact hx.trans (show inner ℝ (u x) (u x) = _ from real_inner_self_eq_norm_sq (u x))

/-- Difference of squares in L² in terms of the quartic derivative error. -/
theorem gradientPair_difference (u v : X) :
    ‖gradientPair u u - gradientPair v v‖ ≤ ‖gradientPair‖*‖u-v‖*(2*‖u‖+‖u-v‖) := by
  have split : gradientPair u u - gradientPair v v = gradientPair (u-v) u + gradientPair v (u-v) := by
    simp only [map_sub,sub_apply]
    abel
  have bound (f g : X) : ‖gradientPair f g‖ ≤ ‖gradientPair‖*‖f‖*‖g‖ :=
    ((gradientPair f).le_opNorm g).trans (mul_le_mul_of_nonneg_right (gradientPair.le_opNorm f) (norm_nonneg _))
  have d := norm_sub_norm_le v u
  rw [norm_sub_rev] at d
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add (bound _ _) (bound _ _)).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left d (mul_nonneg (norm_nonneg gradientPair) (norm_nonneg (u-v)))]

def quarticClass {f : Cell → ℂ} (h : MemH1 f) : X :=
  (fourier_h1_lpNorm_four.choose_spec.2 f h).1.toLp f

theorem quarticClass_ae {f : Cell → ℂ} (h : MemH1 f) : (quarticClass h : Cell → ℂ) =ᵐ[μcell] f :=
  (fourier_h1_lpNorm_four.choose_spec.2 f h).1.coeFn_toLp

theorem quarticClass_norm {f : Cell → ℂ} (h : MemH1 f) : ‖quarticClass h‖ = lpNorm f 4 μcell := by
  rw [quarticClass,Lp.norm_toLp,toReal_eLpNorm]

/-- Finite Fourier projection as a quartic-space element. -/
def quarticProjection (Q : Finset (Fin 3 → ℤ)) (f : Cell → ℂ) : X :=
  (ContinuousMap.toLp 4 μcell ℂ) (fourierSection Q f)

theorem quartic_projection_error {f : Cell → ℂ} (Q : Finset (Fin 3 → ℤ)) (hf : MemH1 f) :
    ‖quarticClass hf-quarticProjection Q f‖ = lpNorm (f-(fourierSection Q f : Cell → ℂ)) 4 μcell := by
  rw [Lp.norm_def,←toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (quarticClass hf) (quarticProjection Q f),
    quarticClass_ae hf,ContinuousMap.coeFn_toLp (p:=4) (𝕜:=ℂ) μcell (fourierSection Q f)] with x hx hf' hg
  exact hx.trans (congrArg₂ (·-·) hf' hg)

/-- The finite L² square is the class of the literal finite spatial field. -/
theorem gradientProjection_square_ae (Q : Finset (Fin 3 → ℤ)) (f : Cell → ℂ) :
    (gradientPair (quarticProjection Q f) (quarticProjection Q f) : Cell → ℝ) =ᵐ[μcell]
      fun x => ‖fourierSection Q f x‖^2 := by
  filter_upwards [gradientPair_square_ae (quarticProjection Q f),
    ContinuousMap.coeFn_toLp (p:=4) (𝕜:=ℂ) μcell (fourierSection Q f)] with x hx hq
  exact hx.trans (congrArg (fun z : ℂ => ‖z‖^2) hq)

end ThermalCrystals.ContinuumTarget
