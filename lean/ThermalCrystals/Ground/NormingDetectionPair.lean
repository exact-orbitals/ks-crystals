import ThermalCrystals.Ground.NormingFieldGate
import ThermalCrystals.Ground.NormingWaveEnergy
import ThermalCrystals.Ground.NormingColumnWeight

/-! # Detection by the field-trimmed wave test -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open GateKinetic PhysicalBoundary
open private norm_sq_column from ThermalCrystals.Ground.NormingColumnWeight

variable {S : Lattice} {n m : ℕ}

/-- The exact unsmoothed pairing loses at most the second moment of the joint
count and field tuple divided by K². The geometric detection mask occurs only
once in the pairing and twice in its lower bound. -/
theorem normingFieldGate_detection (f : Fin m → Rep n) {K : ℝ} (hK : 0<K)
    (η : Rep n) (hη : ∀ q, 0≤η q ∧ η q≤1) (w : ColumnSpace' S n) :
    let u := twoHoleColumnMult S η w
    let v := twoHoleColumnMult S (normingFieldGate f K) u
    ‖u‖^2-(∑ k, ‖twoHoleColumnMult S (f k) u‖^2)/K^2 ≤ (inner ℂ v w).re := by
  intro u v
  let μ := columnMeasure' S n
  let g := normingFieldGate f K
  let density := fun (x : ColumnSpace' S n) (p : ColumnIndex' n) => ‖x p‖^2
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
  have a := mul_le_mul_of_nonneg_right (normingFieldGate_mass_loss f hK q) (sq_nonneg ‖u p‖)
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (η q)^2≤η q by nlinarith [(hη q).1,(hη q).2,mul_nonneg (hη q).1 (sub_nonneg.mpr (hη q).2)])
    (sq_nonneg ‖w p‖)) (normingFieldGate_range f K q).1
  change (1-g q)*_ ≤ _ at a
  change g q*_≤_ at b
  calc _ ≤ g q*‖u p‖^2 := by linarith only [a,show normingJointSquare f q/K^2*‖u p‖^2=normingJointSquare f q*‖u p‖^2/K^2 by ring]
       _ ≤ _ := by rw [up]; linarith only [b,show g q*(η q*‖w p‖^2)=g q*η q*‖w p‖^2 by ring]

/-- If the smoothed test and the unsmoothed input stay in the padded plateau,
only the padded norm of the raw receiving vector enters the approximation error. -/
theorem normingWave_detection_error {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (ι : Q →L[ℂ] ColumnSpace' S n) {τ : ℝ} (hτ : 0<τ) (z : Q) (w : ColumnSpace' S n)
    (P : ColumnSpace' S n →L[ℂ] ColumnSpace' S n) (symm : IsSelfAdjoint P)
    (input : P (ι z)=ι z) (output : P (normingWavePower ι τ 0 (ι z))=normingWavePower ι τ 0 (ι z)) :
    (inner ℂ (ι z) w).re - τ*‖z‖*‖P w‖ ≤ (inner ℂ (normingWavePower ι τ 0 (ι z)) w).re := by
  let d := ι z-normingWavePower ι τ 0 (ι z)
  have fix : P d=d := by dsimp only [d]; rw [map_sub,input,output]
  have eq : inner ℂ d w=inner ℂ d (P w) := by
    calc _ = inner ℂ (P d) w := by rw [fix]
         _ = _ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp symm) _ _
  have h : (inner ℂ d w).re ≤ τ*‖z‖*‖P w‖ := by
    rw [eq]
    exact (re_inner_le_norm (𝕜 := ℂ) d (P w)).trans
      (mul_le_mul_of_nonneg_right (normingWave_approx ι hτ z) (norm_nonneg _))
  dsimp only [d] at h
  rw [inner_sub_left,Complex.sub_re] at h
  linarith only [h]

end ThermalCrystals.Ground
