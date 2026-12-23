module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.UniformSpace.Equiv

/-! # Hilbert realization of a closed positive form with its inner product -/

@[expose] public noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground

universe v u

/-- A complete form space whose evaluation has the exact prescribed
range and whose inner product is the prescribed complex form. -/
structure NormingFormRealization (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (domain : Set K) (pair : K → K → ℂ) where
  Carrier : Type v
  [normed : NormedAddCommGroup Carrier]
  [hilbert : InnerProductSpace ℂ Carrier]
  [complete : CompleteSpace Carrier]
  evaluation : Carrier →L[ℂ] K
  contractive : ‖evaluation‖≤1
  range_eq : Set.range evaluation=domain
  represents : ∀ z θ, inner ℂ z θ=pair (evaluation z) (evaluation θ)

attribute [instance] NormingFormRealization.normed NormingFormRealization.hilbert NormingFormRealization.complete

/-- The evaluation of a realization is injective. -/
theorem NormingFormRealization.evaluation_injective {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {domain : Set K} {pair : K → K → ℂ}
    (Q : NormingFormRealization.{v, u} K domain pair) : Function.Injective Q.evaluation := by
  intro x y h
  have h0 : Q.evaluation (x - y) = Q.evaluation 0 := by rw [map_sub, h, sub_self, map_zero]
  have hxy := Q.represents (x - y) (x - y)
  rw [h0, ← Q.represents 0 0, inner_zero_left] at hxy
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hxy)

/-- The underlying vector space equipped with the specified form. -/
def FormCopy (X : Type v) (_ : X → X → ℂ) := X

instance {X : Type v} [AddCommGroup X] (B : X → X → ℂ) : AddCommGroup (FormCopy X B) :=
  inferInstanceAs (AddCommGroup X)

instance {X : Type v} [AddCommGroup X] [Module ℂ X] (B : X → X → ℂ) : Module ℂ (FormCopy X B) :=
  inferInstanceAs (Module ℂ X)

/-- A fixed-system equivalence with the original complete graph norm proves completeness
of the Hilbert form norm. Only mass domination enters the evaluation bound. -/
theorem exists_normingFormRealization {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (ev : X →L[ℂ] K) {domain : Set K} (range_eq : Set.range ev=domain) (pair : K → K → ℂ)
    (symm : ∀ z w, conj (pair (ev w) (ev z))=pair (ev z) (ev w))
    (add : ∀ z w v, pair (ev (z+w)) (ev v)=pair (ev z) (ev v)+pair (ev w) (ev v))
    (smul : ∀ z w (a : ℂ), pair (ev (a•z)) (ev w)=conj a*pair (ev z) (ev w))
    (mass : ∀ z, ‖ev z‖^2≤(pair (ev z) (ev z)).re)
    {A B : ℝ} (ha : 0≤A) (hb : 0≤B)
    (lower : ∀ z, ‖z‖^2≤A*(pair (ev z) (ev z)).re)
    (upper : ∀ z, (pair (ev z) (ev z)).re≤B*‖z‖^2) :
    Nonempty (NormingFormRealization.{v,u} K domain pair) := by
  let b (x y : X) := pair (ev x) (ev y)
  let W := FormCopy X b
  let e : W ≃ₗ[ℂ] X :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let core : InnerProductSpace.Core ℂ W :=
    { inner := fun x y => b (e x) (e y)
      conj_inner_symm := fun x y => symm _ _
      re_inner_nonneg := fun x => (sq_nonneg _).trans (mass _)
      add_left := fun x y z => add _ _ _
      smul_left := fun x y a => smul _ _ _
      definite := by
        intro x hx
        have h := lower (e x)
        change b (e x) (e x)=0 at hx
        change ‖e x‖^2≤A*(b (e x) (e x)).re at h
        rw [hx,Complex.zero_re,mul_zero] at h
        exact e.injective (by rw [map_zero]; exact norm_eq_zero.mp (by nlinarith [norm_nonneg (e x)])) }
  let nw : NormedAddCommGroup W := @InnerProductSpace.Core.toNormedAddCommGroup ℂ W _ _ _ core
  let iw : InnerProductSpace ℂ W := InnerProductSpace.ofCore core.toCore
  have diag (x : W) : ‖x‖^2=(b (e x) (e x)).re := inner_self_eq_norm_sq (𝕜 := ℂ) x |>.symm
  have lo (x : W) : ‖e x‖≤Real.sqrt A*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt ha,diag]
    exact lower _
  have hi (x : X) : ‖e.symm x‖≤Real.sqrt B*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hb,diag,e.apply_symm_apply]
    exact upper _
  let eqv : W ≃ᵤ X :=
    { e.toEquiv with
      uniformContinuous_toFun := (e.toLinearMap.mkContinuous (Real.sqrt A) lo).uniformContinuous
      uniformContinuous_invFun := (e.symm.toLinearMap.mkContinuous (Real.sqrt B) hi).uniformContinuous }
  let : CompleteSpace W := eqv.completeSpace_iff.mpr inferInstance
  let J : W →L[ℂ] K := (ev.toLinearMap.comp e.toLinearMap).mkContinuous 1 fun x => by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [diag]
    exact mass _
  refine ⟨⟨W,J,ContinuousLinearMap.opNorm_le_bound J zero_le_one (fun x => ?_),?_,fun _ _ => rfl⟩⟩
  · rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [diag]
    exact mass _
  · rw [← range_eq]
    change Set.range ((ev : X → K) ∘ (e : W → X))=_
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]

end ThermalCrystals.Ground
