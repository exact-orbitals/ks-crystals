import ThermalCrystals.Ground.HarmonicGrowthReproduction

/-! # Transferred ray derivatives for compact harmonic averages -/

noncomputable section
open MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Laplacian Convolution
namespace ThermalCrystals.Ground.HarmonicGrowth

private abbrev mulL := ContinuousLinearMap.mul ℝ ℝ

/-- Each differentiation acts on the same compactly supported radial averaging function. -/
def rayWeight {n : ℕ} (v : Space n) : ℕ → Space n → ℝ
  | 0 => weight
  | k+1 => fun x => fderiv ℝ (rayWeight v k) x v

theorem rayWeight_regular {n : ℕ} (v : Space n) (k : ℕ) :
    ContDiff ℝ ∞ (rayWeight v k) ∧ HasCompactSupport (rayWeight v k) := by
  induction k with
  | zero => exact ⟨smooth_weight,compact_weight⟩
  | succ k ih => exact ⟨(ih.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
      ih.2.fderiv_apply ℝ v⟩

theorem harmonic_scaled_convolution {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ x, (Δ u) x = 0) (c : Space n) (R : ℝ) (x : Space n) :
    ((fun z => u (c + R • z)) ⋆[mulL,volume] weight) x =
      (∫ y : Space n, weight y)*u (c+R • x) := by
  rw [convolution_eq_swap]
  convert harmonic_reproduction hu hl (c+R • x) (-R) using 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp [mulL]
  rw [smul_sub,neg_smul]
  simp only [sub_eq_add_neg,add_assoc]
  ring

theorem smooth_of_harmonic {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ x, (Δ u) x = 0) : ContDiff ℝ ∞ u := by
  let M := ∫ x : Space n, weight x
  have hM : M ≠ 0 := (weight_mass_pos n).ne'
  have eqn : u = fun x => M⁻¹*(u ⋆[mulL,volume] weight) x := by
    funext x
    have id : (u ⋆[mulL,volume] weight) x = M * u x := by
      simpa only [zero_add,one_smul] using harmonic_scaled_convolution hu hl 0 1 x
    rw [id,← mul_assoc,inv_mul_cancel₀ hM,one_mul]
  rw [eqn]
  exact contDiff_const.mul (compact_weight.contDiff_convolution_right mulL hu.continuous.locallyIntegrable smooth_weight)

theorem iterated_ray_convolution {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    (v : Space n) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => (f ⋆[mulL,volume] weight) (s • v)) t =
      (f ⋆[mulL,volume] rayWeight v k) (t • v) := by
  induction k generalizing t with
  | zero => simp [rayWeight]
  | succ k ih =>
    rw [iteratedDeriv_succ,funext ih]
    obtain ⟨hs,hc⟩ := rayWeight_regular v k
    have hd := hc.hasFDerivAt_convolution_right (μ := volume) mulL hf.locallyIntegrable (hs.of_le (by simp)) (t • v)
    have lin : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const v
    refine (hd.comp_hasDerivAt t lin).deriv.trans ?_
    exact convolution_precompR_apply mulL hf.locallyIntegrable (hc.fderiv ℝ)
      (hs.continuous_fderiv (by simp)) (t • v) v

/-- The convolution expression for derivatives at a given centre separates the scale Rᵏ
from the fixed compact weight independently of the growth of u. -/
theorem harmonic_scaled_ray_jet {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ x, (Δ u) x = 0) (c v : Space n) (k : ℕ) (R : ℝ) :
    (∫ y : Space n, weight y) * (R^k * iteratedDeriv k (fun s : ℝ => u (c+s • v)) 0) =
      ∫ y, u (c+R • y)*rayWeight v k (-y) := by
  let f := fun z : Space n => u (c+R • z)
  let p := fun s : ℝ => u (c+s • v)
  have fc : Continuous f := hu.continuous.comp (continuous_const.add (continuous_const_smul R))
  have ps : ContDiff ℝ k p := (smooth_of_harmonic hu hl).of_le (by simp) |>.comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  have eqn : (fun s : ℝ => (f ⋆[mulL,volume] weight) (s • v)) =
      fun s => (∫ y : Space n, weight y)*p (R*s) := by
    funext s
    rw [show (f ⋆[mulL,volume] weight) (s • v) = _ from harmonic_scaled_convolution hu hl c R (s • v),smul_smul]
  have h := iterated_ray_convolution fc v k 0
  rw [eqn,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul ps R] at h
  simpa only [f,p,mul_zero,zero_smul,smul_eq_mul,convolution_def,ContinuousLinearMap.mul_apply',zero_sub] using h

end ThermalCrystals.Ground.HarmonicGrowth
