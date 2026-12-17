import ThermalCrystals.Ground.LiftSecondTagVaryingForm
import Mathlib.Topology.UniformSpace.Equiv

/-! # Complete Hilbert domain for the variable second-tag energy -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

universe u

/-- A realization of the exact physical pairing on the same complete graph.
The continuous linear equivalence preserves all original rows. -/
structure SecondTagFormDomain (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : X → X → ℝ) where
  Carrier : Type u
  [normed : NormedAddCommGroup Carrier]
  [hilbert : InnerProductSpace ℝ Carrier]
  [complete : CompleteSpace Carrier]
  toGraph : Carrier ≃L[ℝ] X
  represents : ∀ z θ, inner ℝ z θ = q (toGraph z) (toGraph θ)

attribute [instance] SecondTagFormDomain.normed SecondTagFormDomain.hilbert SecondTagFormDomain.complete

private def FormCopy (X : Type u) (_ : X → X → ℝ) := X
private instance {X : Type u} [AddCommGroup X] (q : X → X → ℝ) : AddCommGroup (FormCopy X q) :=
  inferInstanceAs (AddCommGroup X)
private instance {X : Type u} [AddCommGroup X] [Module ℝ X] (q : X → X → ℝ) : Module ℝ (FormCopy X q) :=
  inferInstanceAs (Module ℝ X)

private theorem formDomain {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : X → X → ℝ) {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (bounds : ∀ z, a*‖z‖^2≤q z z ∧ q z z≤b*‖z‖^2)
    (sym : ∀ z θ, q z θ=q θ z) (add : ∀ x y z, q (x+y) z=q x z+q y z)
    (smul : ∀ x z (c : ℝ), q (c•x) z=c*q x z) : Nonempty (SecondTagFormDomain X q) := by
  let W := FormCopy X q
  let e : W ≃ₗ[ℝ] X :=
    { toFun := fun z => z
      invFun := fun z => z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun x y => q (e x) (e y)
      conj_inner_symm := fun x y => sym _ _
      re_inner_nonneg := fun x => (mul_nonneg ha.le (sq_nonneg _)).trans (bounds (e x)).1
      add_left := fun x y z => add _ _ _
      smul_left := fun x y c => smul _ _ _
      definite := by
        intro x hx
        change q (e x) (e x)=0 at hx
        have h := (bounds (e x)).1
        rw [hx] at h
        have hz := nonpos_of_mul_nonpos_right h ha
        exact e.injective (by rw [map_zero]; exact norm_eq_zero.mp (by nlinarith [norm_nonneg (e x)])) }
  let nw : NormedAddCommGroup W := @InnerProductSpace.Core.toNormedAddCommGroup ℝ W _ _ _ core
  let iw : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  have diag (x : W) : ‖x‖^2=q (e x) (e x) := (real_inner_self_eq_norm_sq x).symm
  have lo (x : W) : ‖e x‖≤Real.sqrt a⁻¹*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr ha.le),diag,←div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
    exact (bounds _).1
  have hi (x : X) : ‖e.symm x‖≤Real.sqrt b*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hb,diag,e.apply_symm_apply]
    exact (bounds _).2
  let E : W ≃L[ℝ] X :=
    { e with
      continuous_toFun := (e.toLinearMap.mkContinuous (Real.sqrt a⁻¹) lo).continuous
      continuous_invFun := (e.symm.toLinearMap.mkContinuous (Real.sqrt b) hi).continuous }
  let uniform : W ≃ᵤ X :=
    { e.toEquiv with
      uniformContinuous_toFun := E.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := E.symm.toContinuousLinearMap.uniformContinuous }
  let : CompleteSpace W := uniform.completeSpace_iff.mpr inferInstance
  exact ⟨⟨W,E,fun _ _ => rfl⟩⟩

variable {m : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Retain the full y-dependent form in the left side of the lifted equation
on the physical section graph. Uniform form comparability suffices. -/
theorem secondTagVaryingDomain (I : F →L[ℝ] H) (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    {a b : ℝ} (ha : 0<a) (ha1 : a≤1) (hb : 1≤b)
    (sym : ∀ᵐ y ∂volume, (B y).toLinearMap.IsSymmetric)
    (bounds : ∀ᵐ y ∂volume, ∀ z : F, a*‖z‖^2 ≤ inner ℝ (B y z) z ∧ inner ℝ (B y z) z ≤ b*‖z‖^2) :
    Nonempty (SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B)) := by
  apply formDomain _ ha (by linarith : 0≤b) (secondTagVaryingPair_compare I B ha1 hb bounds) (secondTagVaryingPair_symm I B sym)
  · intro x y z
    simp only [secondTagVaryingPair,map_add,inner_add_left,Finset.sum_add_distrib]
    ring
  · intro x z c
    simp only [secondTagVaryingPair,map_smul,real_inner_smul_left,←Finset.mul_sum]
    ring

set_option maxHeartbeats 1500000 in
/-- A physical spectator mask acts on the realized varying graph. The local
IMS loss is the original spectator-gradient cost measured on its true value. -/
theorem secondTagVaryingDomain_mask {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : F →L[ℝ] H) (hinj : Function.Injective I) (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] V)
    (compat : I.comp A=K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m))) (D : SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B))
    (ims : ∀ᵐ y ∂volume, ∀ z : F,
      inner ℝ (B y (A z)) (A z) ≤ inner ℝ (B y z) (A (A z)) + ‖E (I z)‖^2) :
    let J := (energyValue I).comp D.toGraph.toContinuousLinearMap
    let S := energyMaskMap (m:=m) I hinj A K compat
    let T := D.toGraph.symm.toContinuousLinearMap.comp (S.comp D.toGraph.toContinuousLinearMap)
    J.comp T = (K.compLpL 2 volume).comp J ∧ Function.Injective J ∧
      ∀ z : D.Carrier, ‖T z‖^2 ≤ inner ℝ z (T (T z)) + ‖E.compLpL 2 volume (J z)‖^2 := by
  intro J S T
  have acts (z : D.Carrier) : D.toGraph (T z)=S (D.toGraph z) := D.toGraph.apply_symm_apply _
  refine ⟨ContinuousLinearMap.ext (fun z => ?_), (energyValue_injective (m:=m) I hinj).comp D.toGraph.injective,fun z => ?_⟩
  · change energyValue I (D.toGraph (T z))=K.compLpL 2 volume (energyValue I (D.toGraph z))
    rw [acts]
    exact transverseMask_value I A K compat _
  · let q := secondTagVaryingPair I B
    have lhs : ‖T z‖^2 = q (S (D.toGraph z)) (S (D.toGraph z)) :=
      (real_inner_self_eq_norm_sq (T z)).symm.trans ((D.represents (T z) (T z)).trans
        (congrArg (fun w => q w w) (acts z)))
    have act2 : D.toGraph (T (T z))=S (S (D.toGraph z)) :=
      (acts (T z)).trans (congrArg S (acts z))
    have rhs : inner ℝ z (T (T z)) = q (D.toGraph z) (S (S (D.toGraph z))) :=
      (D.represents z (T (T z))).trans (congrArg (q (D.toGraph z)) act2)
    have h := secondTagVaryingPair_mask I A K E compat sym B ims (D.toGraph z)
    exact lhs.trans_le (h.trans_eq (congrArg (fun t : ℝ => t+‖E.compLpL 2 volume (J z)‖^2) rhs.symm))

end ThermalCrystals.Ground.LiftRegularity
