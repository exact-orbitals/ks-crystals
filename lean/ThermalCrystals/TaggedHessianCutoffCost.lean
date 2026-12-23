module

public import ThermalCrystals.CountConfigurationCutoff
public import Mathlib.Algebra.Order.Chebyshev

/-! # The commutator of the kinetic energy with a function of the count -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Interacting.TaggedHessian
open SmoothMultiplier RadialCountCutoff

/-- The first-order operator `correction` at almost every configuration. -/
theorem correction_ae (S : Lattice) {n : ℕ} {g : Rep n} (D : Derivatives S g) (u : SpaceSpinL2 S n) :
    ⇑(correction S D u) =ᵐ[fermionConfigMeasure S n] fun q => (-(1/2:ℂ))*
      ∑ i, ∑ a, ((D.dd i a q:ℂ)*u q+2*(D.d i a q:ℂ)*WeightedDerivatives.first S u i a q) := by
  let v (i : Fin n) (a : Fin 3) := mult S (D.dd i a) u + (2:ℂ) • mult S (D.d i a) (WeightedDerivatives.first S u i a)
  have value (i a) : ⇑(v i a) =ᵐ[fermionConfigMeasure S n] fun q =>
      (D.dd i a q:ℂ)*u q+2*(D.d i a q:ℂ)*WeightedDerivatives.first S u i a q := by
    filter_upwards [Lp.coeFn_add (mult S (D.dd i a) u) ((2:ℂ) • mult S (D.d i a) (WeightedDerivatives.first S u i a)),
      Lp.coeFn_smul (2:ℂ) (mult S (D.d i a) (WeightedDerivatives.first S u i a)),mult_ae S (D.dd i a) u,mult_ae S (D.d i a) (WeightedDerivatives.first S u i a)] with q h₁ h₂ h₃ h₄
    rw [show v i a q = _ from h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul]
    ring
  have row (i : Fin n) := Lp.coeFn_fun_finsetSum Finset.univ (v i)
  have outer := Lp.coeFn_fun_finsetSum Finset.univ (fun i => ∑ a,v i a)
  filter_upwards [Lp.coeFn_smul (-(1/2:ℂ)) (∑ i,∑ a,v i a),outer,ae_all_iff.mpr row,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (value i))] with q h₁ h₂ h₃ h₄
  simp only [h₃,h₄] at h₂
  exact h₁.trans (congrArg ((-(1/2:ℂ))*·) h₂)

private theorem square_linear_le {ι : Type*} (I : Finset ι) (d : ι → ℝ) (w : ι → ℂ) :
    ‖∑ i ∈ I,(d i:ℂ)*w i‖^2 ≤ (∑ i ∈ I,(d i)^2)*(∑ i ∈ I,‖w i‖^2) := by
  have bd := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I (fun i => (d i:ℂ)*w i)) 2
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at bd
  exact bd.trans (by simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq I (fun i => |d i|) (fun i => ‖w i‖))

/-- The square of the commutator at one configuration, by the Cauchy–Schwarz inequality over the
electrons `I` for which the smoothed count has a nonzero derivative. -/
theorem count_cutoff_cost {ι : Type*} [Fintype ι] (I : Finset ι) (d dd : ι → ℝ) (s s₂ : ℝ)
    (u : ℂ) (w : ι → ℂ) (outside : ∀ i ∉ I,d i=0) :
    let scalar := ∑ i, (s₂*d i*d i+s*dd i)
    let val := (-(1/2:ℂ))*(∑ i,(((s₂*d i*d i+s*dd i:ℝ):ℂ)*u + 2*(s:ℂ)*(d i:ℂ)*w i))
    ‖val‖^2 ≤ (1/2:ℝ)*scalar^2*‖u‖^2 +
      2*s^2*(∑ i∈I,d i^2)*(∑ i∈I,‖w i‖^2) := by
  classical
  intro scalar val
  let X := (-(1/2:ℂ))*(scalar:ℂ)*u
  let Y := -(s:ℂ)*(∑ i∈I,(d i:ℂ)*w i)
  have reduce : (∑ i,(d i:ℂ)*w i) = ∑ i∈I,(d i:ℂ)*w i :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [outside i hi]).symm
  have eqn : val = X+Y := by
    dsimp [val,X,Y,scalar]
    push_cast
    simp only [Finset.sum_add_distrib,←Finset.sum_mul,show ∀ i, 2*(s:ℂ)*(d i:ℂ)*w i = (2*(s:ℂ))*((d i:ℂ)*w i) from fun i => by ring,
      ←Finset.mul_sum,reduce]
    ring
  have nX : ‖X‖ = (1/2:ℝ)*|scalar| *‖u‖ := by simp [X]
  have nY : ‖Y‖ = |s| *‖∑ i∈I,(d i:ℂ)*w i‖ := by simp [Y]
  rw [eqn]
  have bd := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2).trans add_sq_le
  rw [nX,nY] at bd
  simp only [mul_pow,sq_abs] at bd
  nlinarith only [bd,mul_le_mul_of_nonneg_left (square_linear_le I d w) (by positivity : 0≤2*s^2)]
end ThermalCrystals.Interacting.TaggedHessian
