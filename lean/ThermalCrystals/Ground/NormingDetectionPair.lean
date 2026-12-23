module

public import ThermalCrystals.Ground.NormingFieldCutoff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import ThermalCrystals.Ground.NormingColumnWeight

/-! # Detection by the field-trimmed wave test -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open SmoothMultiplier Interacting

variable {S : Lattice} {n m : ℕ}

/-- The exact unsmoothed pairing loses at most the second moment of the joint
count and field tuple divided by K². The geometric detection mask occurs only
once in the pairing and twice in its lower bound. -/
theorem normingFieldCutoff_detection (f : Fin m → Rep n) {K : ℝ} (hK : 0<K)
    (η : Rep n) (hη : ∀ q, 0≤η q ∧ η q≤1) (w : ColumnSpace' S n) :
    let u := twoHoleColumnMult S η w
    let v := twoHoleColumnMult S (normingFieldCutoff f K) u
    ‖u‖^2-(∑ k, ‖twoHoleColumnMult S (f k) u‖^2)/K^2 ≤ (inner ℂ v w).re := by
  intro u v
  let μ := twoTagColumnMeasure S n
  let g := normingFieldCutoff f K
  let density := fun (x : ColumnSpace' S n) (p : TwoColumnIndex n) => ‖x p‖^2
  have hi (x : ColumnSpace' S n) : Integrable (density x) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp x)
  have hinner := L2.integrable_inner (𝕜 := ℂ) v w
  rw [L2.inner_def,← RCLike.re_to_complex,←integral_re hinner]
  simp_rw [norm_sq_column]
  rw [← integral_finsetSum _ (fun k _ => hi (twoHoleColumnMult S (f k) u)),←integral_div,
    ←integral_sub (hi u) ((integrable_finsetSum _ (fun k _ => hi (twoHoleColumnMult S (f k) u))).div_const _)]
  apply integral_mono_ae ((hi u).sub ((integrable_finsetSum _ (fun k _ => hi (twoHoleColumnMult S (f k) u))).div_const _))
    hinner.re
  filter_upwards [twoHoleColumnMult_ae η w,twoHoleColumnMult_ae g u,
    ae_all_iff.mpr (fun k => twoHoleColumnMult_ae (f k) u)] with p hu hv hf
  let q := p.2.2.2
  change u p=(η q:ℂ)*w p at hu
  have eq (k : Fin m) : ‖twoHoleColumnMult S (f k) u p‖^2=(f k q)^2*‖u p‖^2 := by
    simp [hf k,mul_pow,Real.norm_eq_abs,q]
  have up : ‖u p‖^2=(η q)^2*‖w p‖^2 := by simp [hu,mul_pow,Real.norm_eq_abs]
  have ip : (inner ℂ (v p) (w p)).re = g q*η q*‖w p‖^2 := by
    change v p=_ at hv
    rw [hv,hu]
    change (inner ℂ ((g q:ℂ) • ((η q:ℂ) • w p)) (w p)).re = _
    rw [inner_smul_left,inner_smul_left,inner_self_eq_norm_sq_to_K]
    simp [←Complex.ofReal_pow,mul_assoc]
  change ‖u p‖^2-(∑ k, ‖twoHoleColumnMult S (f k) u p‖^2)/K^2≤(inner ℂ (v p) (w p)).re
  simp_rw [eq]
  rw [← Finset.sum_mul,ip]
  change ‖u p‖^2 - normingJointSquare f q*‖u p‖^2/K^2 ≤ _
  have a := mul_le_mul_of_nonneg_right (normingFieldCutoff_mass_loss f hK q) (sq_nonneg ‖u p‖)
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (η q)^2≤η q by nlinarith [(hη q).1,(hη q).2,mul_nonneg (hη q).1 (sub_nonneg.mpr (hη q).2)])
    (sq_nonneg ‖w p‖)) (normingFieldCutoff_range f K q).1
  change (1-g q)*_ ≤ _ at a
  change g q*_≤_ at b
  calc _ ≤ g q*‖u p‖^2 := by linarith only [a,show normingJointSquare f q/K^2*‖u p‖^2=normingJointSquare f q*‖u p‖^2/K^2 by ring]
       _ ≤ _ := by rw [up]; linarith only [b,show g q*(η q*‖w p‖^2)=g q*η q*‖w p‖^2 by ring]

end ThermalCrystals.Ground
